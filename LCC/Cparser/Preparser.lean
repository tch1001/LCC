/-
  LCC — Lean C Compiler
  Port of cparser/pre_parser.mly + Lexer.mll context machinery (OCaml,
  unverified in CompCert too).

  The verified LR(1) parser (`LCC.Cparser.Parser`) cannot resolve the
  typedef-name ambiguity of C by itself: an identifier must arrive as
  `TYPEDEF_NAME`, `VAR_NAME` or `OTHER_NAME`.  CompCert runs a first,
  unverified menhir pass (`pre_parser.mly`) whose semantic actions
  classify every identifier while tracking scopes (`save_context`),
  `typedef` declarations (`declare_typename`) and shadowing
  (`declare_varname`); `Lexer.tokens_stream` then replays the recorded
  tokens with their final classification.

  This file is a recursive-descent transcription of that grammar: each nonterminal is a structurally total definition over an explicit fuel
  index and token cursor, and the same side effects run at the same points
  (see the doc-comment of every function for the rule it transcribes).  Entry
  point: `classify`.
-/
import LCC.Cparser.Lexer
import Std.Data.HashSet

set_option linter.unusedVariables false

namespace LCC.Cparser.Preparser

open LCC.Cparser (loc PreToken)
open LCC.Cparser.Parser (token)

/-! ## Token kinds -/

/-- Token kinds (payload-free view of `Parser.token`, plus `NAME` for a
    not-yet-classified identifier). Used for lookahead decisions. -/
inductive TK : Type where
  | XOR_ASSIGN
  | WHILE
  | VOLATILE
  | VOID
  | VAR_NAME
  | UNSIGNED
  | UNION
  | UNDERSCORE_BOOL
  | TYPEDEF_NAME
  | TYPEDEF
  | TILDE
  | SWITCH
  | SUB_ASSIGN
  | STRUCT
  | STRING_LITERAL
  | STATIC_ASSERT
  | STATIC
  | STAR
  | SLASH
  | SIZEOF
  | SIGNED
  | SHORT
  | SEMICOLON
  | RPAREN
  | RIGHT_ASSIGN
  | RIGHT
  | RETURN
  | RESTRICT
  | REGISTER
  | RBRACK
  | RBRACE
  | QUESTION
  | PTR
  | PRAGMA
  | PLUS
  | PERCENT
  | PACKED
  | OTHER_NAME
  | OR_ASSIGN
  | NORETURN
  | NEQ
  | MUL_ASSIGN
  | MOD_ASSIGN
  | MINUS
  | LT
  | LPAREN
  | LONG
  | LEQ
  | LEFT_ASSIGN
  | LEFT
  | LBRACK
  | LBRACE
  | INT
  | INLINE
  | INC
  | IF_
  | HAT
  | GT
  | GOTO
  | GEQ
  | GENERIC
  | FOR
  | FLOAT16
  | FLOAT
  | EXTERN
  | EQEQ
  | EQ
  | EOF
  | ENUM
  | ELSE
  | ELLIPSIS
  | DOUBLE
  | DOT
  | DO
  | DIV_ASSIGN
  | DEFAULT
  | DEC
  | CONTINUE
  | CONSTANT
  | CONST
  | COMMA
  | COLON
  | CHAR
  | CASE
  | BUILTIN_VA_ARG
  | BUILTIN_OFFSETOF
  | BREAK
  | BARBAR
  | BAR
  | BANG
  | AUTO
  | ATTRIBUTE
  | ASM
  | AND_ASSIGN
  | ANDAND
  | AND
  | ALIGNOF
  | ALIGNAS
  | ADD_ASSIGN
  | NAME
  deriving DecidableEq, Repr, Inhabited

/-- Printable name of a token kind (for error messages). -/
def TK.toString : TK → String
  | .XOR_ASSIGN => "XOR_ASSIGN"
  | .WHILE => "WHILE"
  | .VOLATILE => "VOLATILE"
  | .VOID => "VOID"
  | .VAR_NAME => "VAR_NAME"
  | .UNSIGNED => "UNSIGNED"
  | .UNION => "UNION"
  | .UNDERSCORE_BOOL => "UNDERSCORE_BOOL"
  | .TYPEDEF_NAME => "TYPEDEF_NAME"
  | .TYPEDEF => "TYPEDEF"
  | .TILDE => "TILDE"
  | .SWITCH => "SWITCH"
  | .SUB_ASSIGN => "SUB_ASSIGN"
  | .STRUCT => "STRUCT"
  | .STRING_LITERAL => "STRING_LITERAL"
  | .STATIC_ASSERT => "STATIC_ASSERT"
  | .STATIC => "STATIC"
  | .STAR => "STAR"
  | .SLASH => "SLASH"
  | .SIZEOF => "SIZEOF"
  | .SIGNED => "SIGNED"
  | .SHORT => "SHORT"
  | .SEMICOLON => "SEMICOLON"
  | .RPAREN => "RPAREN"
  | .RIGHT_ASSIGN => "RIGHT_ASSIGN"
  | .RIGHT => "RIGHT"
  | .RETURN => "RETURN"
  | .RESTRICT => "RESTRICT"
  | .REGISTER => "REGISTER"
  | .RBRACK => "RBRACK"
  | .RBRACE => "RBRACE"
  | .QUESTION => "QUESTION"
  | .PTR => "PTR"
  | .PRAGMA => "PRAGMA"
  | .PLUS => "PLUS"
  | .PERCENT => "PERCENT"
  | .PACKED => "PACKED"
  | .OTHER_NAME => "OTHER_NAME"
  | .OR_ASSIGN => "OR_ASSIGN"
  | .NORETURN => "NORETURN"
  | .NEQ => "NEQ"
  | .MUL_ASSIGN => "MUL_ASSIGN"
  | .MOD_ASSIGN => "MOD_ASSIGN"
  | .MINUS => "MINUS"
  | .LT => "LT"
  | .LPAREN => "LPAREN"
  | .LONG => "LONG"
  | .LEQ => "LEQ"
  | .LEFT_ASSIGN => "LEFT_ASSIGN"
  | .LEFT => "LEFT"
  | .LBRACK => "LBRACK"
  | .LBRACE => "LBRACE"
  | .INT => "INT"
  | .INLINE => "INLINE"
  | .INC => "INC"
  | .IF_ => "IF_"
  | .HAT => "HAT"
  | .GT => "GT"
  | .GOTO => "GOTO"
  | .GEQ => "GEQ"
  | .GENERIC => "GENERIC"
  | .FOR => "FOR"
  | .FLOAT16 => "FLOAT16"
  | .FLOAT => "FLOAT"
  | .EXTERN => "EXTERN"
  | .EQEQ => "EQEQ"
  | .EQ => "EQ"
  | .EOF => "EOF"
  | .ENUM => "ENUM"
  | .ELSE => "ELSE"
  | .ELLIPSIS => "ELLIPSIS"
  | .DOUBLE => "DOUBLE"
  | .DOT => "DOT"
  | .DO => "DO"
  | .DIV_ASSIGN => "DIV_ASSIGN"
  | .DEFAULT => "DEFAULT"
  | .DEC => "DEC"
  | .CONTINUE => "CONTINUE"
  | .CONSTANT => "CONSTANT"
  | .CONST => "CONST"
  | .COMMA => "COMMA"
  | .COLON => "COLON"
  | .CHAR => "CHAR"
  | .CASE => "CASE"
  | .BUILTIN_VA_ARG => "BUILTIN_VA_ARG"
  | .BUILTIN_OFFSETOF => "BUILTIN_OFFSETOF"
  | .BREAK => "BREAK"
  | .BARBAR => "BARBAR"
  | .BAR => "BAR"
  | .BANG => "BANG"
  | .AUTO => "AUTO"
  | .ATTRIBUTE => "ATTRIBUTE"
  | .ASM => "ASM"
  | .AND_ASSIGN => "AND_ASSIGN"
  | .ANDAND => "ANDAND"
  | .AND => "AND"
  | .ALIGNOF => "ALIGNOF"
  | .ALIGNAS => "ALIGNAS"
  | .ADD_ASSIGN => "ADD_ASSIGN"
  | .NAME => "identifier"

instance : ToString TK := ⟨TK.toString⟩

/-- Kind and location of a verified-parser token. -/
def tokInfo : token → TK × loc
  | .XOR_ASSIGN l => (.XOR_ASSIGN, l)
  | .WHILE l => (.WHILE, l)
  | .VOLATILE l => (.VOLATILE, l)
  | .VOID l => (.VOID, l)
  | .VAR_NAME (_, l) => (.VAR_NAME, l)
  | .UNSIGNED l => (.UNSIGNED, l)
  | .UNION l => (.UNION, l)
  | .UNDERSCORE_BOOL l => (.UNDERSCORE_BOOL, l)
  | .TYPEDEF_NAME (_, l) => (.TYPEDEF_NAME, l)
  | .TYPEDEF l => (.TYPEDEF, l)
  | .TILDE l => (.TILDE, l)
  | .SWITCH l => (.SWITCH, l)
  | .SUB_ASSIGN l => (.SUB_ASSIGN, l)
  | .STRUCT l => (.STRUCT, l)
  | .STRING_LITERAL (_, l) => (.STRING_LITERAL, l)
  | .STATIC_ASSERT l => (.STATIC_ASSERT, l)
  | .STATIC l => (.STATIC, l)
  | .STAR l => (.STAR, l)
  | .SLASH l => (.SLASH, l)
  | .SIZEOF l => (.SIZEOF, l)
  | .SIGNED l => (.SIGNED, l)
  | .SHORT l => (.SHORT, l)
  | .SEMICOLON l => (.SEMICOLON, l)
  | .RPAREN l => (.RPAREN, l)
  | .RIGHT_ASSIGN l => (.RIGHT_ASSIGN, l)
  | .RIGHT l => (.RIGHT, l)
  | .RETURN l => (.RETURN, l)
  | .RESTRICT l => (.RESTRICT, l)
  | .REGISTER l => (.REGISTER, l)
  | .RBRACK l => (.RBRACK, l)
  | .RBRACE l => (.RBRACE, l)
  | .QUESTION l => (.QUESTION, l)
  | .PTR l => (.PTR, l)
  | .PRAGMA (_, l) => (.PRAGMA, l)
  | .PLUS l => (.PLUS, l)
  | .PERCENT l => (.PERCENT, l)
  | .PACKED l => (.PACKED, l)
  | .OTHER_NAME (_, l) => (.OTHER_NAME, l)
  | .OR_ASSIGN l => (.OR_ASSIGN, l)
  | .NORETURN l => (.NORETURN, l)
  | .NEQ l => (.NEQ, l)
  | .MUL_ASSIGN l => (.MUL_ASSIGN, l)
  | .MOD_ASSIGN l => (.MOD_ASSIGN, l)
  | .MINUS l => (.MINUS, l)
  | .LT l => (.LT, l)
  | .LPAREN l => (.LPAREN, l)
  | .LONG l => (.LONG, l)
  | .LEQ l => (.LEQ, l)
  | .LEFT_ASSIGN l => (.LEFT_ASSIGN, l)
  | .LEFT l => (.LEFT, l)
  | .LBRACK l => (.LBRACK, l)
  | .LBRACE l => (.LBRACE, l)
  | .INT l => (.INT, l)
  | .INLINE l => (.INLINE, l)
  | .INC l => (.INC, l)
  | .IF_ l => (.IF_, l)
  | .HAT l => (.HAT, l)
  | .GT l => (.GT, l)
  | .GOTO l => (.GOTO, l)
  | .GEQ l => (.GEQ, l)
  | .GENERIC l => (.GENERIC, l)
  | .FOR l => (.FOR, l)
  | .FLOAT16 l => (.FLOAT16, l)
  | .FLOAT l => (.FLOAT, l)
  | .EXTERN l => (.EXTERN, l)
  | .EQEQ l => (.EQEQ, l)
  | .EQ l => (.EQ, l)
  | .EOF _ => (.EOF, default)
  | .ENUM l => (.ENUM, l)
  | .ELSE l => (.ELSE, l)
  | .ELLIPSIS l => (.ELLIPSIS, l)
  | .DOUBLE l => (.DOUBLE, l)
  | .DOT l => (.DOT, l)
  | .DO l => (.DO, l)
  | .DIV_ASSIGN l => (.DIV_ASSIGN, l)
  | .DEFAULT l => (.DEFAULT, l)
  | .DEC l => (.DEC, l)
  | .CONTINUE l => (.CONTINUE, l)
  | .CONSTANT (_, l) => (.CONSTANT, l)
  | .CONST l => (.CONST, l)
  | .COMMA l => (.COMMA, l)
  | .COLON l => (.COLON, l)
  | .CHAR l => (.CHAR, l)
  | .CASE l => (.CASE, l)
  | .BUILTIN_VA_ARG l => (.BUILTIN_VA_ARG, l)
  | .BUILTIN_OFFSETOF l => (.BUILTIN_OFFSETOF, l)
  | .BREAK l => (.BREAK, l)
  | .BARBAR l => (.BARBAR, l)
  | .BAR l => (.BAR, l)
  | .BANG l => (.BANG, l)
  | .AUTO l => (.AUTO, l)
  | .ATTRIBUTE l => (.ATTRIBUTE, l)
  | .ASM l => (.ASM, l)
  | .AND_ASSIGN l => (.AND_ASSIGN, l)
  | .ANDAND l => (.ANDAND, l)
  | .AND l => (.AND, l)
  | .ALIGNOF l => (.ALIGNOF, l)
  | .ALIGNAS l => (.ALIGNAS, l)
  | .ADD_ASSIGN l => (.ADD_ASSIGN, l)

/-- Kind and location of a pre-token; an unclassified identifier is `NAME`. -/
def preInfo : PreToken → TK × loc
  | .name _ l => (.NAME, l)
  | .tok t => tokInfo t

/-! ## Identifier classes and contexts (OCaml `Pre_parser_aux` / `Lexer.mll`) -/

/-- OCaml `Pre_parser_aux.identifier_type`. -/
inductive IdKind : Type where
  | varId | typedefId | otherId
  deriving DecidableEq, Repr, Inhabited

/-- The verified-parser token for a classified identifier
    (OCaml `Lexer.tokens_stream`, the `VAR_NAME | TYPEDEF_NAME` case). -/
def mkName (k : IdKind) (id : String) (l : loc) : token :=
  match k with
  | .varId => .VAR_NAME (id, l)
  | .typedefId => .TYPEDEF_NAME (id, l)
  | .otherId => .OTHER_NAME (id, l)

/-- OCaml `Lexer.types_context : SSet.t ref`: the set of identifiers that
    currently denote typedef names.  Saving a context is just keeping the
    (persistent) value. -/
abbrev Ctx := Std.HashSet String

/-- OCaml `CBuiltins.builtins.builtin_typedefs` (x86): the typedef names in
    scope before any declaration (`Lexer.init_ctx`). -/
def builtinTypedefs : List String := ["__builtin_va_list"]

/-- OCaml `Lexer.init_ctx`. -/
def initCtx : Ctx := Std.HashSet.ofList builtinTypedefs

/-- A reference to an already emitted identifier token: the OCaml
    `identifier_type ref` cell of `VAR_NAME`/`TYPEDEF_NAME` becomes an index
    into the output array (`set_id_type` patches that slot). -/
structure IdRef where
  id : String
  loc : loc
  idx : Nat
  deriving Repr, Inhabited

/-- How a declarator position may be filled (which of the grammar's
    `declarator` / `abstract_declarator` families are live there). -/
structure DeclMode where
  /-- A `declarator` (with identifier) is allowed here. -/
  allowName : Bool
  /-- An `abstract_declarator` is allowed here. -/
  allowAbstract : Bool
  deriving Repr, Inhabited

/-- `init_declarator`, `typedef_declarator`, `struct_declarator`,
    `function_definition`: identifier required. -/
def DeclMode.declOnly : DeclMode := ⟨true, false⟩
/-- `parameter_declaration`: `declarator` or `abstract_declarator`. -/
def DeclMode.param : DeclMode := ⟨true, true⟩
/-- `type_name`: abstract declarators only. -/
def DeclMode.abstractOnly : DeclMode := ⟨false, true⟩

/-! ## Token conservation

The state index records the original lexer stream. Its invariant is a
proof, so no second token stream or post-hoc comparison is needed at run
time. It covers all paths through the recursive grammar and its loops.
-/

/-- Erase only identifier classes. Retain names, locations and all other
    tokens, including literal payloads. -/
def eraseClass : token → PreToken
  | .VAR_NAME (id, l) | .TYPEDEF_NAME (id, l) | .OTHER_NAME (id, l) => .name id l
  | t => .tok t

/-- The public API can also receive already classified names. -/
def original : PreToken → PreToken
  | .tok t => eraseClass t
  | .name id l => .name id l

@[simp] theorem eraseClass_mkName (k : IdKind) (id : String) (l : loc) :
    eraseClass (mkName k id l) = .name id l := by
  cases k <;> rfl

/-- Retag the token in its actual array slot. A reference can never
    overwrite the spelling or location, or turn punctuation into a name. -/
def retag (k : IdKind) : token → token
  | .VAR_NAME (id, l) | .TYPEDEF_NAME (id, l) | .OTHER_NAME (id, l) => mkName k id l
  | t => t

@[simp] theorem eraseClass_retag (k : IdKind) (t : token) :
    eraseClass (retag k t) = eraseClass t := by
  cases t <;> first | rfl | exact eraseClass_mkName _ _ _

private theorem eraseClass_modify (k : IdKind) (ts : List token) (i : Nat) :
    (ts.modify i (retag k)).map eraseClass = ts.map eraseClass := by
  induction ts generalizing i with
  | nil => cases i <;> rfl
  | cons t ts ih =>
    cases i with
    | zero => exact congrArg (fun a => a :: ts.map eraseClass) (eraseClass_retag k t)
    | succ i => exact congrArg (List.cons (eraseClass t)) (ih i)

/-- The only overrides in CompCert's preparser are the declaration form
    of a name and names in a separate namespace. A typedef-use tag always
    requires a successful lookup. -/
inductive Override where
  | varId | otherId

def Override.kind : Override → IdKind
  | .varId => .varId
  | .otherId => .otherId

/-- Relational name-resolution rules, indexed by the remaining source,
    the emitted word and the active typedef context. Context restoration
    can only select a context reached on an earlier prefix of this source.
    A new typedef requires both a preceding typedef keyword and the actual
    declarator spelling, location and position. These rules intentionally
    leave the syntactic scheduling of the actions to the grammar. -/
inductive Resolution (source : List PreToken) : List PreToken → List token → Ctx → Prop
  | initial : Resolution source source [] initCtx
  | lookup {rest out ctx id l}
      (prev : Resolution source (.name id l :: rest) out ctx) :
      Resolution source (.tok (mkName (if id ∈ ctx then .typedefId else .varId) id l) :: rest)
        out ctx
  | emit {rest out ctx t} (prev : Resolution source (.tok t :: rest) out ctx) :
      Resolution source rest (out ++ [t]) ctx
  | override {rest out ctx} (prev : Resolution source rest out ctx)
      (i : Nat) (k : Override) :
      Resolution source rest (out.modify i (retag k.kind)) ctx
  | bindType {rest out ctx} {keyword i : Nat} {id : String} {l locKeyword : loc}
      (prev : Resolution source rest out ctx)
      (before : keyword < i)
      (word : out[keyword]? = some (token.TYPEDEF locKeyword))
      (name : out[i]? = some (token.VAR_NAME (id, l))) :
      Resolution source rest out (ctx.insert id)
  | shadow {rest out ctx} (prev : Resolution source rest out ctx) (id : String) :
      Resolution source rest out (ctx.erase id)
  | restore {rest out ctx oldRest oldOut oldCtx}
      (prev : Resolution source rest out ctx)
      (saved : Resolution source oldRest oldOut oldCtx)
      (before : oldOut.length ≤ out.length) : Resolution source rest out oldCtx

theorem Resolution.conserved {source input : List PreToken} {out : List token} {ctx : Ctx}
    (h : Resolution source input out ctx) :
    out.map eraseClass ++ input.map original = source.map original := by
  induction h with
  | initial => rfl
  | lookup _ ih =>
    simpa only [List.map_cons, original, eraseClass_mkName] using ih
  | emit _ ih =>
    simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, original] using ih
  | override _ _ _ ih => simpa only [eraseClass_modify] using ih
  | bindType _ _ _ _ ih | shadow _ _ ih | restore _ _ _ ih _ => exact ih

/-- The saved context retains the token position at the time of saving.
    The associated derivation is erased. -/
structure SavedCtx (source : List PreToken) where
  names : Ctx
  position : Nat
  captured : ∃ rest out, Resolution source rest out names ∧ out.length = position

/-- OCaml `'id fun_declarator_ctx` (pre_parser.mly header): what
    `direct_declarator` learnt about the declarator, used by
    `function_definition1` to set up the context of the function body. -/
inductive DeclKind (source : List PreToken) : Type where
  /-- `Decl_ident`: a bare identifier so far. -/
  | ident
  /-- `Decl_other`: not a plain function declarator (pointer, array, nested). -/
  | other
  /-- `Decl_fun ctx`: `ident ( parameter_type_list )`; `ctx` restores the
      context in which the parameters are declared. -/
  | fn (ctx : SavedCtx source)
  /-- `Decl_krfun ids`: `ident ( identifier_list? )`, K&R style. -/
  | krfun (ids : List String)

/-- Result of a declarator: the declared identifier (`none` for an abstract
    declarator) and its `DeclKind`. -/
structure Decl (source : List PreToken) where
  id : Option IdRef
  kind : DeclKind source

/-! ## Parser state and monad -/

/-- State of the pre-parser: the remaining input (whose head is replaced
    in place by its classified form the first time the parser looks at an
    identifier — this is the OCaml lexer's `PRE_NAME` / second-token
    protocol: the kind of an identifier is decided when the parser asks
    for it, after the reductions triggered by the `PRE_NAME` lookahead),
    the tokens emitted so far and the current typedef-name context. -/
structure St (source : List PreToken) where
  input : List PreToken
  out : Array token
  ctx : Ctx
  /-- Last token consumed by the recursive-descent pre-parser.  CompCert's
      incremental Menhir driver keeps the same information in its two-token
      error buffer.  It has no effect on identifier classification. -/
  previous : Option token := none
  resolved : Resolution source input out.toList ctx
  lastConsumed : previous.map eraseClass = (out.toList.map eraseClass).getLast?

theorem St.conserved {source : List PreToken} (s : St source) :
    s.out.toList.map eraseClass ++ s.input.map original = source.map original :=
  s.resolved.conserved

/-- Structured form of a recursive-descent pre-parser failure.  `classify`
    still renders this to its historical `String` API; source-aware callers
    can use `classifyDetailed` without reparsing an error string. -/
structure ParseError where
  loc : loc
  previous : Option token := none
  invalid : Option PreToken := none
  /-- Zero-based position of `invalid` in the original pre-token stream.
      When the failure is at implicit end of input, this is the stream length. -/
  tokenIndex : Nat := 0
  message : String
deriving Repr

def ParseError.render (error : ParseError) : String :=
  s!"{error.loc.filename}:{error.loc.lineno}: syntax error (pre-parser): {error.message}"

instance : ToString ParseError := ⟨ParseError.render⟩

/-- The reported position splits the original stream into consumed and
    remaining parts. A lookup or later override may have changed the
    class, so both sides compare identifiers by spelling and location. -/
def AtCursor (source : List PreToken) (e : ParseError) : Prop :=
  ∃ before after : List PreToken,
    before ++ after = source.map original ∧ e.tokenIndex = before.length ∧
    e.previous.map eraseClass = before.getLast? ∧
    e.invalid.map original = after.head? ∧
    e.loc = (e.invalid.map fun t => (preInfo t).2).getD default

/-- The internal exception carries an erased witness. Public entry points
    expose the same structured errors as before. -/
abbrev Failure (source : List PreToken) := { e : ParseError // AtCursor source e }

abbrev M (source : List PreToken) := StateT (St source) (Except (Failure source))

variable {source : List PreToken}

/-- Location of the current token (for error messages). -/
def curLoc : M source loc := do
  match (← get).input with
  | t :: _ => pure (preInfo t).2
  | [] => pure default

def St.failure (state : St source) (msg : String) : Failure source :=
  ⟨{ loc := (state.input.head?.map fun t => (preInfo t).2).getD default
     previous := state.previous
     invalid := state.input.head?
     tokenIndex := state.out.size
     message := msg },
   state.out.toList.map eraseClass, state.input.map original, state.conserved,
   by simp, state.lastConsumed, by simp, rfl⟩

/-- Raise a located syntax error. -/
def fail (msg : String) : M source α := do
  throw ((← get).failure msg)

/-- Raw kind of the current token: `NAME` for an identifier that has not
    been classified yet.  Never classifies. -/
def peek : M source TK := do
  match (← get).input with
  | t :: _ => pure (preInfo t).1
  | [] => pure .EOF

/-- Raw kind of the token after the current one (only ever used to look for
    a punctuator, so it never needs classification). -/
def peek2 : M source TK := do
  match (← get).input with
  | _ :: t :: _ => pure (preInfo t).1
  | _ => pure .EOF

/-- Memoize one head classification without consuming the name. -/
@[inline] def St.classifyHead (s : St source) {id : String} {l : loc} {rest : List PreToken}
    (h : s.input = .name id l :: rest) : St source :=
  { s with
    input := .tok (mkName (if id ∈ s.ctx then .typedefId else .varId) id l) :: rest
    resolved := .lookup (h ▸ s.resolved) }

/-- OCaml `Lexer.lexer` (the `Some id` branch): classify the identifier at
    the head of the input according to the current context, memoizing the
    result in the input list.  Returns the (possibly already classified)
    kind of the current token. -/
def peekC : M source TK := do
  let s ← get
  match h : s.input with
  | .name id l :: rest =>
    let k := if s.ctx.contains id then IdKind.typedefId else IdKind.varId
    set (s.classifyHead h)
    pure (tokInfo (mkName k id l)).1
  | t :: _ => pure (preInfo t).1
  | [] => pure .EOF

/-- Is this (classified) kind an identifier token? -/
def TK.isName : TK → Bool
  | .NAME | .VAR_NAME | .TYPEDEF_NAME => true
  | _ => false

/-- Consume the current token and emit it (identifiers are classified
    first).  Returns the index of the emitted token. -/
def next : M source Nat := do
  let _ ← peekC
  let s ← get
  match h : s.input with
  | .tok t :: rest =>
    let index := s.out.size
    set ({ s with
      input := rest
      out := s.out.push t
      previous := some t
      lastConsumed := by simp
      resolved := by
        rw [Array.toList_push]
        exact .emit (h ▸ s.resolved) } : St source)
    pure index
  | .name _ _ :: _ => fail "internal: unclassified identifier"
  | [] => fail "unexpected end of input"

/-- Consume the current token, which must be of kind `k`. -/
def expect (k : TK) : M source Unit := do
  let k' ← peek
  if k' == k then discard next
  else fail s!"unexpected {k'}, expected {k}"

/-- Consume the current token if it is of kind `k`. -/
def accept (k : TK) : M source Bool := do
  if (← peek) == k then discard next; pure true else pure false

/-- OCaml `set_id_type`: re-classify an already emitted identifier. -/
def setIdType (r : IdRef) (k : Override) : M source Unit :=
  modify fun s => { s with
    out := s.out.modify r.idx (retag k.kind)
    lastConsumed := by rw [Array.toList_modify, eraseClass_modify]; exact s.lastConsumed
    resolved := by simpa only [Array.toList_modify] using s.resolved.override r.idx k }

/-- `general_identifier: typedef_name | var_name`: consume an identifier
    (of either classification) and return a reference to it. -/
def generalIdentifier : M source IdRef := do
  let k ← peekC
  match (← get).input with
  | .tok (.VAR_NAME (id, l)) :: _ | .tok (.TYPEDEF_NAME (id, l)) :: _ =>
    let idx ← next
    pure { id, loc := l, idx }
  | _ => fail s!"unexpected {k}, expected identifier"

/-- `var_name: PRE_NAME VAR_NAME`: an identifier that is not a typedef name. -/
def varName : M source IdRef := do
  let k ← peekC
  if k == .VAR_NAME then generalIdentifier
  else if k == .TYPEDEF_NAME then fail "unexpected typedef name, expected a variable name"
  else fail s!"unexpected {k}, expected identifier"

/-- `typedef_name: PRE_NAME TYPEDEF_NAME`. -/
def typedefName : M source IdRef := do
  let k ← peekC
  if k == .TYPEDEF_NAME then generalIdentifier
  else fail s!"unexpected {k}, expected typedef name"

/-- Declarators, enumerators and identifiers in other namespaces can
    override either result of a typedef lookup. -/
def identifierAs (k : Override) : M source IdRef := do
  let i ← generalIdentifier
  setIdType i k
  pure i

/-- `%inline other_identifier`: a `general_identifier` re-classified as
    `OtherId` (tags, members, labels, attribute words, asm operand names). -/
def otherIdentifier : M source IdRef := identifierAs .otherId

/-- OCaml `Lexer.save_context`: capture the current context; restoring it
    is `restoreCtx`. -/
def saveCtx : M source (SavedCtx source) := do
  let s ← get
  pure ⟨s.ctx, s.out.size, s.input, s.out.toList, s.resolved, Array.length_toList⟩

/-- Restoring an earlier context may not install a future declaration. -/
def restoreCtx (c : SavedCtx source) : M source Unit := do
  let s ← get
  if h : c.position ≤ s.out.size then
    set ({ s with
      ctx := c.names
      resolved := by
        obtain ⟨rest, out, saved, hpos⟩ := c.captured
        exact .restore s.resolved saved (by rw [hpos, Array.length_toList]; exact h) } : St source)
  else fail "internal: future typedef context"

/-- OCaml `Lexer.declare_varname`: `id` no longer denotes a type. -/
def declareVarname (id : String) : M source Unit :=
  modify fun s => { s with ctx := s.ctx.erase id, resolved := s.resolved.shadow id }

def isTypedefKeyword : Option token → Bool
  | some (.TYPEDEF _) => true
  | _ => false

private theorem isTypedefKeyword_sound {t : Option token} (h : isTypedefKeyword t = true) :
    ∃ l, t = some (.TYPEDEF l) := by
  unfold isTypedefKeyword at h
  split at h
  · exact ⟨_, rfl⟩
  · contradiction

/-- A successful declaration must refer to a previous typedef keyword
    and its emitted declarator. The grammar supplies both array indices. -/
def declareTypename (keyword : Nat) (r : IdRef) : M source Unit := do
  let s ← get
  if h : isTypedefKeyword s.out[keyword]? ∧ keyword < r.idx ∧
      s.out[r.idx]? = some (.VAR_NAME (r.id, r.loc)) then
    set ({ s with
      ctx := s.ctx.insert r.id
      resolved := by
        obtain ⟨_, hk⟩ := isTypedefKeyword_sound h.1
        exact .bindType s.resolved h.2.1 (by simpa using hk) (by simpa using h.2.2) } : St source)
  else fail "internal: invalid typedef declaration"

/-! ## Token classes used for lookahead decisions -/

/-- `storage_class_specifier_no_typedef`. -/
def TK.isStorageNoTypedef : TK → Bool
  | .EXTERN | .STATIC | .AUTO | .REGISTER => true
  | _ => false

/-- `type_qualifier_noattr`. -/
def TK.isTypeQualNoattr : TK → Bool
  | .CONST | .RESTRICT | .VOLATILE => true
  | _ => false

/-- First tokens of `attribute_specifier`. -/
def TK.isAttrStart : TK → Bool
  | .ATTRIBUTE | .PACKED | .ALIGNAS => true
  | _ => false

/-- `function_specifier`. -/
def TK.isFunSpec : TK → Bool
  | .INLINE | .NORETURN => true
  | _ => false

/-- Keyword alternatives of `type_specifier_no_typedef_name` (without the
    `struct_or_union_specifier` / `enum_specifier` ones). -/
def TK.isTypeKeyword : TK → Bool
  | .VOID | .CHAR | .SHORT | .INT | .LONG | .FLOAT | .FLOAT16 | .DOUBLE
  | .SIGNED | .UNSIGNED | .UNDERSCORE_BOOL => true
  | _ => false

/-- First tokens of `type_specifier_no_typedef_name`. -/
def TK.isTypeSpecNoTypedefName (k : TK) : Bool :=
  k.isTypeKeyword || k == .STRUCT || k == .UNION || k == .ENUM

/-- First tokens of `%inline declaration_specifier_no_type`. -/
def TK.isDeclSpecNoType (k : TK) : Bool :=
  k.isStorageNoTypedef || k.isTypeQualNoattr || k.isFunSpec || k.isAttrStart

/-- First tokens of `type_name` / `specifier_qualifier_list` (on a
    classified kind). -/
def TK.startsTypeName (k : TK) : Bool :=
  k.isTypeQualNoattr || k.isAttrStart || k.isTypeSpecNoTypedefName || k == .TYPEDEF_NAME

/-- First tokens of `declaration_specifiers(_)` (on a classified kind):
    what can start a `parameter_declaration` or a `kr_param_declaration`. -/
def TK.startsDeclSpecs (k : TK) : Bool :=
  k.isDeclSpecNoType || k.isTypeSpecNoTypedefName || k == .TYPEDEF_NAME

/-- First tokens of `declaration(_)` (on a classified kind). -/
def TK.startsDeclaration (k : TK) : Bool :=
  k.startsDeclSpecs || k == .TYPEDEF || k == .STATIC_ASSERT

/-- `assignment_operator`. -/
def TK.isAssignOp : TK → Bool
  | .EQ | .MUL_ASSIGN | .DIV_ASSIGN | .MOD_ASSIGN | .ADD_ASSIGN | .SUB_ASSIGN
  | .LEFT_ASSIGN | .RIGHT_ASSIGN | .AND_ASSIGN | .XOR_ASSIGN | .OR_ASSIGN => true
  | _ => false

/-- `unary_operator`. -/
def TK.isUnaryOp : TK → Bool
  | .AND | .STAR | .PLUS | .MINUS | .TILDE | .BANG => true
  | _ => false

/-! ## Grammar

Every function below transcribes one nonterminal of `pre_parser.mly`
(named in its doc-comment).  Expression functions return `true` when the
expression parsed is a bare `unary_expression` (so that
`assignment_expression: unary_expression assignment_operator ...` can be
checked as the LR grammar does). -/

/-- `string_literals_list: STRING_LITERAL+`.  The literals are passed
    through unmerged; concatenation is the driver's job (OCaml does it in
    `Lexer.tokens_stream`). -/
def stringLiteralsList : M source Unit := do
  expect .STRING_LITERAL
  while (← peek) == .STRING_LITERAL do discard next

mutual

/-- `primary_expression` without the `LPAREN` alternatives (those are
    handled in `postfixExpression` / `castExpression` together with the
    type-name forms). -/
def primaryExpression (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    match ← peekC with
    | .VAR_NAME => discard next
    | .TYPEDEF_NAME => fail "unexpected typedef name in expression"
    | .CONSTANT => discard next
    | .STRING_LITERAL => stringLiteralsList
    | .GENERIC => genericSelection fuel
    | k => fail s!"unexpected {k} in expression"

/-- `generic_selection: GENERIC LPAREN assignment_expression COMMA
    generic_assoc_list RPAREN`, with `generic_assoc_list` /
    `generic_association` inlined. -/
def genericSelection (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    expect .GENERIC; expect .LPAREN
    assignmentExpression fuel
    expect .COMMA
    repeat
      if (← peek) == .DEFAULT then discard next else typeName fuel
      expect .COLON
      assignmentExpression fuel
      if !(← accept .COMMA) then break
    expect .RPAREN

/-- The left-recursive suffixes of `postfix_expression`:
    `[expression]`, `(argument_expression_list?)`, `. other_identifier`,
    `-> other_identifier`, `++`, `--`. -/
def postfixSuffixes (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      match ← peek with
      | .LBRACK => discard next; expression fuel; expect .RBRACK
      | .LPAREN =>
        discard next
        if (← peek) != .RPAREN then argumentExpressionList fuel
        expect .RPAREN
      | .DOT | .PTR => discard next; discard otherIdentifier
      | .INC | .DEC => discard next
      | _ => break

/-- `LBRACE initializer_list COMMA? RBRACE` of a compound literal. -/
def compoundLiteralBody (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    expect .LBRACE
    initializerList fuel
    expect .RBRACE

/-- `postfix_expression`. -/
def postfixExpression (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    match ← peek with
    | .BUILTIN_VA_ARG =>
      discard next; expect .LPAREN; assignmentExpression fuel; expect .COMMA; typeName fuel; expect .RPAREN
    | .BUILTIN_OFFSETOF =>
      discard next; expect .LPAREN; typeName fuel; expect .COMMA
      discard otherIdentifier
      while (← peek) == .LBRACK || (← peek) == .DOT do designator fuel
      expect .RPAREN
    | .LPAREN =>
      discard next
      if (← peekC).startsTypeName then
        typeName fuel; expect .RPAREN; compoundLiteralBody fuel
      else
        expression fuel; expect .RPAREN
    | _ => primaryExpression fuel
    postfixSuffixes fuel

/-- `argument_expression_list`. -/
def argumentExpressionList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      assignmentExpression fuel
      if !(← accept .COMMA) then break

/-- `unary_expression`.  Returns `true` (it always is one). -/
def unaryExpression (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    match ← peek with
    | .INC | .DEC => discard next; unaryExpression fuel
    | .SIZEOF =>
      discard next
      if (← peek) == .LPAREN then
        -- `SIZEOF LPAREN type_name RPAREN` vs `SIZEOF unary_expression`
        discard next
        if (← peekC).startsTypeName then
          typeName fuel; expect .RPAREN
          -- `sizeof (T){...}`: the compound-literal shift wins over the reduce
          if (← peek) == .LBRACE then compoundLiteralBody fuel; postfixSuffixes fuel
        else
          expression fuel; expect .RPAREN; postfixSuffixes fuel
      else unaryExpression fuel
    | .ALIGNOF => discard next; expect .LPAREN; typeName fuel; expect .RPAREN
    | k =>
      if k.isUnaryOp then discard next; discard (castExpression fuel)
      else postfixExpression fuel

/-- `cast_expression: unary_expression | LPAREN type_name RPAREN
    cast_expression`.  Returns whether the result is a `unary_expression`. -/
def castExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← peek) == .LPAREN then
      discard next
      if (← peekC).startsTypeName then
        typeName fuel; expect .RPAREN
        if (← peek) == .LBRACE then
          compoundLiteralBody fuel; postfixSuffixes fuel; pure true
        else
          discard (castExpression fuel); pure false
      else
        expression fuel; expect .RPAREN; postfixSuffixes fuel; pure true
    else
      unaryExpression fuel; pure true

/-- One left-associative binary level (`multiplicative_expression` ...
    `logical_or_expression`): `sub (op sub)*`. -/
def binaryLevel (fuel : Nat) (ops : List TK) (sub : M source Bool) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let mut u ← sub
    while ops.contains (← peek) do
      discard next
      discard sub
      u := false
    pure u

/-- `multiplicative_expression`. -/
def multiplicativeExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.STAR, .SLASH, .PERCENT] (castExpression fuel)
/-- `additive_expression`. -/
def additiveExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.PLUS, .MINUS] (multiplicativeExpression fuel)
/-- `shift_expression`. -/
def shiftExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.LEFT, .RIGHT] (additiveExpression fuel)
/-- `relational_expression`. -/
def relationalExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.LT, .GT, .LEQ, .GEQ] (shiftExpression fuel)
/-- `equality_expression`. -/
def equalityExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.EQEQ, .NEQ] (relationalExpression fuel)
/-- `and_expression`. -/
def andExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.AND] (equalityExpression fuel)
/-- `exclusive_or_expression`. -/
def exclusiveOrExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.HAT] (andExpression fuel)
/-- `inclusive_or_expression`. -/
def inclusiveOrExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.BAR] (exclusiveOrExpression fuel)
/-- `logical_and_expression`. -/
def logicalAndExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.ANDAND] (inclusiveOrExpression fuel)
/-- `logical_or_expression`. -/
def logicalOrExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    binaryLevel fuel [.BARBAR] (logicalAndExpression fuel)

/-- `conditional_expression`. -/
def conditionalExpression (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let u ← logicalOrExpression fuel
    if (← peek) == .QUESTION then
      discard next; expression fuel; expect .COLON; discard (conditionalExpression fuel)
      pure false
    else pure u

/-- `%inline constant_expression: conditional_expression`. -/
def constantExpression (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    discard (conditionalExpression fuel)

/-- `assignment_expression: conditional_expression | unary_expression
    assignment_operator assignment_expression`. -/
def assignmentExpression (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let u ← conditionalExpression fuel
    let k ← peek
    if k.isAssignOp then
      if !u then fail s!"unexpected {k}: the left-hand side of an assignment must be a unary expression"
      discard next
      assignmentExpression fuel

/-- `expression: assignment_expression (COMMA assignment_expression)*`. -/
def expression (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      assignmentExpression fuel
      if !(← accept .COMMA) then break

-- ### Declaration specifiers

/-- `declaration_specifiers(phantom)`, `declaration_specifiers_typedef`
    and `specifier_qualifier_list(phantom)`, merged into one loop that
    enforces the same constraint: exactly one "type" is given, and if it is
    a `typedef_name` no other type specifier follows it (6.7.7 6: in
    `unsigned t:4` a typedef name `t` after a type specifier is a
    declarator).

    - `allowTypedef`: the `TYPEDEF` keyword may occur (once) —
      `declaration(_)`, not `parameter_declaration` / `kr_param_declaration`;
    - `allowStorage`: storage-class and function specifiers may occur —
      `declaration_specifiers`, not `specifier_qualifier_list`.

    Returns the index of `TYPEDEF` if seen (i.e. which of `declaration`'s
    alternatives applies). -/
def declarationSpecifiers (fuel : Nat) (allowTypedef allowStorage : Bool) : M source (Option Nat) := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    -- `seenType`: none | some true (typedef_name) | some false (other type specifier)
    let mut seenType : Option Bool := none
    let mut keyword : Option Nat := none
    repeat
      let k ← peekC
      if allowStorage && (k.isStorageNoTypedef || k.isFunSpec) then discard next
      else if k.isTypeQualNoattr then discard next
      else if k.isAttrStart then attributeSpecifier fuel
      else if k == .TYPEDEF && allowTypedef && keyword.isNone then keyword := some (← next)
      else if k == .TYPEDEF_NAME && seenType.isNone then discard next; seenType := some true
      else if k.isTypeKeyword && seenType != some true then discard next; seenType := some false
      else if (k == .STRUCT || k == .UNION) && seenType != some true then
        structOrUnionSpecifier fuel; seenType := some false
      else if k == .ENUM && seenType != some true then enumSpecifier fuel; seenType := some false
      else break
    if seenType.isNone then
      fail s!"unexpected {← peek}, expected a type specifier"
    pure keyword

/-- `struct_or_union_specifier: struct_or_union attribute_specifier_list
    other_identifier? LBRACE struct_declaration_list RBRACE
    | struct_or_union attribute_specifier_list other_identifier`. -/
def structOrUnionSpecifier (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    discard next -- STRUCT | UNION
    attributeSpecifierList fuel
    if (← peek).isName then
      discard otherIdentifier
      if (← accept .LBRACE) then structDeclarationList fuel; expect .RBRACE
    else
      expect .LBRACE; structDeclarationList fuel; expect .RBRACE

/-- `struct_declaration_list: struct_declaration*`. -/
def structDeclarationList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    while (← peek) != .RBRACE && (← peek) != .EOF do structDeclaration fuel

/-- `struct_declaration: specifier_qualifier_list(struct_declaration)
    struct_declarator_list? SEMICOLON | static_assert_declaration`. -/
def structDeclaration (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← peek) == .STATIC_ASSERT then staticAssertDeclaration fuel
    else
      discard (declarationSpecifiers fuel false false)
      if (← peek) != .SEMICOLON then
        repeat
          structDeclarator fuel
          if !(← accept .COMMA) then break
      expect .SEMICOLON

/-- `struct_declarator: declarator | declarator? COLON constant_expression`. -/
def structDeclarator (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← peek) != .COLON then discard (declarator fuel .declOnly)
    if (← accept .COLON) then constantExpression fuel

/-- `enum_specifier: ENUM attribute_specifier_list other_identifier? LBRACE
    enumerator_list COMMA? RBRACE | ENUM attribute_specifier_list
    other_identifier`. -/
def enumSpecifier (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    expect .ENUM
    attributeSpecifierList fuel
    if (← peek).isName then
      discard otherIdentifier
      if (← accept .LBRACE) then enumeratorList fuel; expect .RBRACE
    else
      expect .LBRACE; enumeratorList fuel; expect .RBRACE

/-- `enumerator_list: declare_varname(enumerator) (COMMA
    declare_varname(enumerator))*` (with the trailing `COMMA?` of
    `enum_specifier`). -/
def enumeratorList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      enumerator fuel
      if !(← accept .COMMA) then break
      if (← peek) == .RBRACE then break

/-- `enumerator: enumeration_constant (EQ constant_expression)?` wrapped in
    `declare_varname(_)`; `enumeration_constant: general_identifier
    { set_id_type i VarId }`. -/
def enumerator (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let i ← identifierAs .varId
    if (← accept .EQ) then constantExpression fuel
    declareVarname i.id

/-- `attribute_specifier_list: attribute_specifier*`. -/
def attributeSpecifierList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    while (← peek).isAttrStart do attributeSpecifier fuel

/-- `attribute_specifier: ATTRIBUTE LPAREN LPAREN gcc_attribute_list RPAREN
    RPAREN | PACKED LPAREN argument_expression_list RPAREN | ALIGNAS LPAREN
    argument_expression_list RPAREN | ALIGNAS LPAREN type_name RPAREN`. -/
def attributeSpecifier (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    match ← peek with
    | .ATTRIBUTE =>
      discard next; expect .LPAREN; expect .LPAREN
      gccAttributeList fuel
      expect .RPAREN; expect .RPAREN
    | .PACKED =>
      discard next; expect .LPAREN; argumentExpressionList fuel; expect .RPAREN
    | .ALIGNAS =>
      discard next; expect .LPAREN
      if (← peekC).startsTypeName then typeName fuel else argumentExpressionList fuel
      expect .RPAREN
    | k => fail s!"unexpected {k}, expected an attribute"

/-- `gcc_attribute_list: gcc_attribute (COMMA gcc_attribute)*`. -/
def gccAttributeList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      gccAttribute fuel
      if !(← accept .COMMA) then break

/-- `gcc_attribute: | gcc_attribute_word | gcc_attribute_word LPAREN
    argument_expression_list? RPAREN | gcc_attribute_word LPAREN typedef_name
    COMMA argument_expression_list RPAREN { set_id_type i VarId }`;
    `gcc_attribute_word: other_identifier | CONST | PACKED`. -/
def gccAttribute (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let k ← peek
    if k.isName then discard otherIdentifier
    else if k == .CONST || k == .PACKED then discard next
    else return -- empty attribute
    if (← accept .LPAREN) then
      let k2 ← peekC
      if k2 == .TYPEDEF_NAME then
        -- GCC's `format(printf, 1, 2)` where the first word is a typedef name
        let i ← typedefName
        expect .COMMA
        argumentExpressionList fuel
        setIdType i .varId
      else if k2 != .RPAREN then argumentExpressionList fuel
      expect .RPAREN

/-- `static_assert_declaration: STATIC_ASSERT LPAREN constant_expression
    COMMA string_literals_list RPAREN SEMICOLON`. -/
def staticAssertDeclaration (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    expect .STATIC_ASSERT; expect .LPAREN
    constantExpression fuel
    expect .COMMA
    stringLiteralsList
    expect .RPAREN; expect .SEMICOLON

-- ### Declarators

/-- `type_qualifier_list: type_qualifier+` (`type_qualifier` =
    `type_qualifier_noattr | attribute_specifier`); returns whether it was
    non-empty. -/
def typeQualifierListOpt (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let mut some := false
    repeat
      let k ← peek
      if k.isTypeQualNoattr then discard next; some := true
      else if k.isAttrStart then attributeSpecifier fuel; some := true
      else break
    pure some

/-- `pointer: (STAR type_qualifier_list?)+` / `pointer1*`; returns whether
    at least one `STAR` was consumed. -/
def pointerOpt (fuel : Nat) : M source Bool := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let mut some := false
    while (← peek) == .STAR do
      discard next
      discard (typeQualifierListOpt fuel)
      some := true
    pure some

/-- The array suffixes of `direct_declarator` / `direct_abstract_declarator`:
    `LBRACK type_qualifier_list? optional(assignment_expression, RBRACK)`,
    `LBRACK STATIC type_qualifier_list? assignment_expression RBRACK`,
    `LBRACK type_qualifier_list STATIC assignment_expression RBRACK`. -/
def arraySuffix (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    expect .LBRACK
    if (← accept .STATIC) then
      discard (typeQualifierListOpt fuel)
      assignmentExpression fuel
    else
      discard (typeQualifierListOpt fuel)
      if (← accept .STATIC) then assignmentExpression fuel
      else if (← peek) != .RBRACK then assignmentExpression fuel
    expect .RBRACK

/-- `declarator: declarator_noattrend attribute_specifier_list` (for a
    named declarator; an abstract declarator carries no attributes). -/
def declarator (fuel : Nat) (mode : DeclMode) : M source (Decl source) := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let d ← declaratorNoattrend fuel mode
    if d.id.isSome then attributeSpecifierList fuel
    pure d

/-- `declarator_noattrend: direct_declarator | pointer direct_declarator`
    and `abstract_declarator(phantom): pointer | ioption(pointer)
    direct_abstract_declarator`.  A pointer turns `Decl_ident` into
    `Decl_other`. -/
def declaratorNoattrend (fuel : Nat) (mode : DeclMode) : M source (Decl source) := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let hasPtr ← pointerOpt fuel
    let k ← peek
    if mode.allowAbstract && hasPtr && !(k.isName || k == .LPAREN || k == .LBRACK) then
      -- `abstract_declarator: pointer`
      pure { id := none, kind := .other }
    else
      let d ← directDeclarator fuel mode
      match hasPtr, d.kind with
      | true, .ident => pure { d with kind := .other }
      | _, _ => pure d

/-- `direct_declarator` and `direct_abstract_declarator`, unified.

    Head:
    - `declarator_identifier { set_id_type i VarId; (i, Decl_ident) }`
      (a `TYPEDEF_NAME` here is the `low_prec` case: the identifier is being
      redeclared);
    - `LPAREN save_context declarator RPAREN` /
      `LPAREN save_context abstract_declarator(type_name) RPAREN` — the
      grouping parentheses — unless, where an abstract declarator is
      allowed, the token after `LPAREN` is `RPAREN` or starts a
      `parameter_declaration` (a `TYPEDEF_NAME` in particular: the
      `%prec lowPrec1` resolution of `int f(int (t))`), which is the
      `direct_abstract_declarator: LPAREN context_parameter_type_list? RPAREN`
      alternative;
    - `LBRACK ...` (abstract only).

    Suffixes: array suffixes (`Decl_ident` becomes `Decl_other`) and
    parameter lists `LPAREN context_parameter_type_list RPAREN`
    (`Decl_ident` becomes `Decl_fun ctx`) or, for a named declarator,
    `LPAREN save_context identifier_list? RPAREN` (`Decl_krfun il`). -/
def directDeclarator (fuel : Nat) (mode : DeclMode) : M source (Decl source) := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let k ← peekC
    let mut d : Decl source ← do
      if k.isName then
        if !mode.allowName then fail s!"unexpected {k} in an abstract declarator"
        let i ← identifierAs .varId
        pure { id := some i, kind := .ident }
      else if k == .LPAREN then
        discard next
        let k2 ← peekC
        if mode.allowAbstract && (k2 == .RPAREN || k2.startsDeclSpecs) then
          if k2 != .RPAREN then discard (contextParameterTypeList fuel)
          expect .RPAREN
          pure { id := none, kind := .other }
        else
          let _ ← saveCtx -- `save_context` (its value is unused)
          let d ← declarator fuel mode
          expect .RPAREN
          pure d
      else if k == .LBRACK && mode.allowAbstract then
        pure { id := none, kind := .other }
      else fail s!"unexpected {k}, expected a declarator"
    repeat
      match ← peek with
      | .LBRACK =>
        arraySuffix fuel
        if let .ident := d.kind then d := { d with kind := .other }
      | .LPAREN =>
        discard next
        let k2 ← peekC
        if k2 == .RPAREN then
          discard next
          if let .ident := d.kind then d := { d with kind := .krfun [] }
        else if k2 == .VAR_NAME && d.id.isSome then
          let _ ← saveCtx
          let il ← identifierList fuel
          expect .RPAREN
          if let .ident := d.kind then d := { d with kind := .krfun il }
        else
          let c ← contextParameterTypeList fuel
          expect .RPAREN
          if let .ident := d.kind then d := { d with kind := .fn c }
      | _ => break
    pure d

/-- `identifier_list: var_name (COMMA var_name)*` (K&R parameter names),
    in source order. -/
def identifierList (fuel : Nat) : M source (List String) := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let mut acc := []
    repeat
      let i ← varName
      acc := i.id :: acc
      if !(← accept .COMMA) then break
    pure acc.reverse

/-- `context_parameter_type_list: ctx1 = save_context parameter_type_list
    ctx2 = save_context { ctx1 (); ctx2 }`: the parameters are declared
    (removed from the typedef names), the context is restored, and the
    parameter context is returned for a possible function body. -/
def contextParameterTypeList (fuel : Nat) : M source (SavedCtx source) := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let ctx1 ← saveCtx
    parameterTypeList fuel
    let ctx2 ← saveCtx
    restoreCtx ctx1
    pure ctx2

/-- `parameter_type_list: parameter_list | parameter_list COMMA ELLIPSIS`. -/
def parameterTypeList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      parameterDeclaration fuel
      if !(← accept .COMMA) then break
      if (← accept .ELLIPSIS) then break

/-- `parameter_declaration: declaration_specifiers(parameter_declaration)
    declare_varname(declarator) | declaration_specifiers(parameter_declaration)
    abstract_declarator(parameter_declaration)?`. -/
def parameterDeclaration (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    discard (declarationSpecifiers fuel false true)
    let k ← peekC
    if k.isName || k == .STAR || k == .LPAREN || k == .LBRACK then
      let d ← declarator fuel .param
      if let some i := d.id then declareVarname i.id

/-- `type_name: specifier_qualifier_list(type_name)
    abstract_declarator(type_name)?`. -/
def typeName (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    discard (declarationSpecifiers fuel false false)
    let k ← peek
    if k == .STAR || k == .LPAREN || k == .LBRACK then
      discard (declarator fuel .abstractOnly)

-- ### Initializers

/-- `c_initializer: assignment_expression | LBRACE initializer_list COMMA?
    RBRACE`. -/
def cInitializer (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← accept .LBRACE) then initializerList fuel; expect .RBRACE
    else assignmentExpression fuel

/-- `initializer_list: designation? c_initializer (COMMA designation?
    c_initializer)*`, with the trailing `COMMA?` of its callers. -/
def initializerList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      if (← peek) == .LBRACK || (← peek) == .DOT then designation fuel
      cInitializer fuel
      if !(← accept .COMMA) then break
      if (← peek) == .RBRACE then break

/-- `designation: designator_list EQ`. -/
def designation (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      designator fuel
      if (← peek) != .LBRACK && (← peek) != .DOT then break
    expect .EQ

/-- `designator: LBRACK constant_expression RBRACK | DOT other_identifier`. -/
def designator (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← accept .LBRACK) then constantExpression fuel; expect .RBRACK
    else expect .DOT; discard otherIdentifier

-- ### Declarations

/-- `init_declarator: declare_varname(declarator_noattrend) save_context
    attribute_specifier_list (EQ c_initializer)?`. -/
def initDeclarator (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let d ← declaratorNoattrend fuel .declOnly
    if let some i := d.id then declareVarname i.id
    let _ ← saveCtx
    attributeSpecifierList fuel
    if (← accept .EQ) then cInitializer fuel

/-- `init_declarator_list? SEMICOLON` (the tail of `declaration`, after the
    first `init_declarator` if `first` is `false`). -/
def initDeclaratorListTail (fuel : Nat) (first : Bool) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if first && (← peek) == .SEMICOLON then discard next
    else
      if first then initDeclarator fuel
      while (← accept .COMMA) do initDeclarator fuel
      expect .SEMICOLON

/-- `typedef_declarator: declare_typename(declarator)`. -/
def typedefDeclarator (fuel keyword : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let d ← declarator fuel .declOnly
    if let some i := d.id then declareTypename keyword i

/-- `typedef_declarator_list? SEMICOLON` (the tail of the
    `declaration_specifiers_typedef` alternative of `declaration`). -/
def typedefDeclaratorListOpt (fuel keyword : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← peek) != .SEMICOLON then
      repeat
        typedefDeclarator fuel keyword
        if !(← accept .COMMA) then break
    expect .SEMICOLON

/-- `declaration(block_item)`: `declaration_specifiers init_declarator_list?
    SEMICOLON | declaration_specifiers_typedef typedef_declarator_list?
    SEMICOLON | static_assert_declaration`. -/
def declaration (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← peek) == .STATIC_ASSERT then staticAssertDeclaration fuel
    else
      let isTypedef ← declarationSpecifiers fuel true true
      if let some keyword := isTypedef then typedefDeclaratorListOpt fuel keyword
      else initDeclaratorListTail fuel true

-- ### Statements

/-- `statement`. -/
def statement (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let k ← peek
    if k.isName && (← peek2) == .COLON then
      -- `labeled_statement: other_identifier COLON statement`
      discard otherIdentifier; expect .COLON; statement fuel
    else
      match k with
      | .CASE => discard next; constantExpression fuel; expect .COLON; statement fuel
      | .DEFAULT => discard next; expect .COLON; statement fuel
      | .LBRACE => compoundStatement fuel
      | .IF_ =>
        -- `selection_statement: save_context ifelse_statement1 statement
        --  | save_context IF LPAREN expression RPAREN save_context statement`
        -- `ifelse_statement1: IF LPAREN expression RPAREN ctx = save_context
        --  statement ELSE { ctx () }`
        let ctx ← saveCtx
        discard next; expect .LPAREN; expression fuel; expect .RPAREN
        let ctx2 ← saveCtx
        statement fuel
        if (← peek) == .ELSE then
          restoreCtx ctx2
          discard next
          statement fuel
        restoreCtx ctx
      | .SWITCH =>
        let ctx ← saveCtx
        discard next; expect .LPAREN; expression fuel; expect .RPAREN
        statement fuel
        restoreCtx ctx
      | .WHILE =>
        -- `iteration_statement: save_context WHILE LPAREN expression RPAREN statement`
        let ctx ← saveCtx
        discard next; expect .LPAREN; expression fuel; expect .RPAREN
        statement fuel
        restoreCtx ctx
      | .DO =>
        -- `save_context do_statement1 WHILE LPAREN expression RPAREN SEMICOLON`,
        -- `do_statement1: save_context DO statement { ctx () }`
        let ctx ← saveCtx
        discard next
        statement fuel
        restoreCtx ctx
        expect .WHILE; expect .LPAREN; expression fuel; expect .RPAREN; expect .SEMICOLON
        restoreCtx ctx
      | .FOR =>
        -- `save_context FOR LPAREN for_statement_header
        --  optional(expression, SEMICOLON) optional(expression, RPAREN) statement`
        let ctx ← saveCtx
        discard next; expect .LPAREN
        forStatementHeader fuel
        if (← peek) != .SEMICOLON then expression fuel
        expect .SEMICOLON
        if (← peek) != .RPAREN then expression fuel
        expect .RPAREN
        statement fuel
        restoreCtx ctx
      | .GOTO => discard next; discard otherIdentifier; expect .SEMICOLON
      | .CONTINUE | .BREAK => discard next; expect .SEMICOLON
      | .RETURN =>
        discard next
        if (← peek) != .SEMICOLON then expression fuel
        expect .SEMICOLON
      | .ASM => asmStatement fuel
      | .SEMICOLON => discard next
      | _ => expression fuel; expect .SEMICOLON -- `expression_statement`

/-- `for_statement_header: optional(expression, SEMICOLON) |
    declaration(block_item)`. -/
def forStatementHeader (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← peekC).startsDeclaration then declaration fuel
    else
      if (← peek) != .SEMICOLON then expression fuel
      expect .SEMICOLON

/-- `compound_statement: ctx = save_context LBRACE block_item_list? RBRACE
    { ctx () }`. -/
def compoundStatement (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let ctx ← saveCtx
    expect .LBRACE
    while (← peek) != .RBRACE && (← peek) != .EOF do blockItem fuel
    expect .RBRACE
    restoreCtx ctx

/-- `block_item: declaration(block_item) | statement | PRAGMA`.  A
    (typedef) name followed by `COLON` is a label. -/
def blockItem (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    let k ← peek
    if k == .PRAGMA then discard next
    else if k.isName && (← peek2) == .COLON then statement fuel
    else if (← peekC).startsDeclaration then declaration fuel
    else statement fuel

/-- `asm_statement: ASM asm_attributes LPAREN string_literals_list
    asm_arguments RPAREN SEMICOLON`; `asm_attributes: (CONST | VOLATILE)*`. -/
def asmStatement (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    expect .ASM
    while (← peek) == .CONST || (← peek) == .VOLATILE do discard next
    expect .LPAREN
    stringLiteralsList
    asmArguments fuel
    expect .RPAREN; expect .SEMICOLON

/-- `asm_arguments: | COLON asm_operands | COLON asm_operands COLON
    asm_operands | COLON asm_operands COLON asm_operands COLON asm_flags`. -/
def asmArguments (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← accept .COLON) then
      asmOperands fuel
      if (← accept .COLON) then
        asmOperands fuel
        if (← accept .COLON) then asmFlags fuel

/-- `asm_operands: | asm_operands_ne`; `asm_operands_ne: asm_operand (COMMA
    asm_operand)*`; `asm_operand: asm_op_name string_literals_list LPAREN
    expression RPAREN`; `asm_op_name: | LBRACK other_identifier RBRACK`. -/
def asmOperands (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    if (← peek) == .LBRACK || (← peek) == .STRING_LITERAL then
      repeat
        if (← accept .LBRACK) then discard otherIdentifier; expect .RBRACK
        stringLiteralsList
        expect .LPAREN; expression fuel; expect .RPAREN
        if !(← accept .COMMA) then break

/-- `asm_flags: string_literals_list (COMMA string_literals_list)*`. -/
def asmFlags (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      stringLiteralsList
      if !(← accept .COMMA) then break

-- ### External declarations

/-- `kr_param_declaration: declaration_specifiers(declaration(block_item))
    init_declarator_list? SEMICOLON`. -/
def krParamDeclaration (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    discard (declarationSpecifiers fuel false true)
    initDeclaratorListTail fuel true

/-- `declaration_list: kr_param_declaration+`. -/
def declarationList (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    repeat
      krParamDeclaration fuel
      if !(← peekC).startsDeclSpecs then break

/-- The semantic action of `function_definition1` followed by
    `function_definition: ctx = function_definition1 compound_statement
    { ctx () }`: `ctx` is the `save_context` of `function_definition1`
    (taken after the attributes, or before the K&R `declaration_list`);
    the action (re)installs the parameter context for a `Decl_fun`
    declarator (then re-declares the function name as a variable) or
    declares the K&R parameter names; `ctx` is restored after the body. -/
def functionBody (fuel : Nat) (ctx : SavedCtx source) (func : Decl source) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    match func.kind with
    | .fn c =>
      restoreCtx c
      if let some i := func.id then declareVarname i.id
    | .krfun il => for id in il do declareVarname id
    | _ => pure ()
    compoundStatement fuel
    restoreCtx ctx

/-- `external_declaration: function_definition | declaration(external_declaration)
    | PRAGMA` and `translation_item: external_declaration | SEMICOLON`.

    `function_definition1` and `declaration` share the prefix
    `declaration_specifiers declare_varname(declarator_noattrend)
    save_context attribute_specifier_list`; the next token then decides:
    `LBRACE` — function body; the start of a `kr_param_declaration` — K&R
    `declaration_list` then the body; otherwise the rest of an
    `init_declarator_list`. -/
def translationItem (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    match ← peek with
    | .SEMICOLON | .PRAGMA => discard next
    | .STATIC_ASSERT => staticAssertDeclaration fuel
    | _ =>
      let isTypedef ← declarationSpecifiers fuel true true
      if let some keyword := isTypedef then typedefDeclaratorListOpt fuel keyword
      else if (← peek) == .SEMICOLON then discard next
      else
        let d ← declaratorNoattrend fuel .declOnly
        if let some i := d.id then declareVarname i.id
        let ctx ← saveCtx
        let k ← peek
        if k.isAttrStart || k == .LBRACE then
          attributeSpecifierList fuel
          if (← peek) == .LBRACE then functionBody fuel (← saveCtx) d
          else
            if (← accept .EQ) then cInitializer fuel
            initDeclaratorListTail fuel false
        else if (← peekC).startsDeclSpecs then
          -- `function_definition1: ... ctx = save_context declaration_list`
          declarationList fuel
          functionBody fuel ctx d
        else
          if (← accept .EQ) then cInitializer fuel
          initDeclaratorListTail fuel false

/-- `translation_unit_file: translation_item* EOF`. -/
def translationUnitFile (fuel : Nat) : M source Unit := do
  match fuel with
  | 0 => fail "pre-parser recursion limit exceeded"
  | fuel + 1 =>
    while (← peek) != .EOF do translationItem fuel
    match (← get).input with
    | [] => pure () -- An implicit EOF is supplied by finishOutput below.
    | _ :: rest =>
      discard next
      if !rest.isEmpty then fail "tokens after EOF"

end

/-! ## Entry point -/

/-- Supply a missing EOF for direct callers. Lexer streams already carry
    it. Checking the array's final slot takes constant time. -/
def finishOutput (out : Array token) : List token :=
  if out.back? = some (.EOF ()) then out.toList else (out.push (.EOF ())).toList

/-- Structured counterpart of `classify`.  Successful output is identical;
    failures retain the actual previous/current token context for the
    source-aware driver. -/
def classifyDetailed (toks : List PreToken) : Except ParseError (List token) :=
  let initial : St toks :=
    { input := toks, out := #[], ctx := initCtx, resolved := .initial, lastConsumed := rfl }
  match StateT.run (translationUnitFile (toks.length * 1024 + 1024)) initial with
  | .ok ((), s) =>
    match s.input with
    | [] => .ok (finishOutput s.out)
    | _ :: _ => .error (s.failure "unconsumed pre-parser input").val
  | .error error => .error error.val

/-- Run the pre-parser (OCaml `Lexer.tokens_stream` minus string-literal
    concatenation): classify every identifier of `toks` and return the
    token list for `LCC.Cparser.Parser.translation_unit_file`, ending with
    `EOF`.  The initial typedef names are `builtinTypedefs`.  The historical
    string-shaped error API is preserved exactly. -/
def classify (toks : List PreToken) : Except String (List token) :=
  match classifyDetailed toks with
  | .ok tokens => .ok tokens
  | .error error => .error (toString error)

/-! ## Tests -/

section Tests

open LCC.Cparser.Lexer (tokenize)

/-- Location on line `n` of the test file `"t"`. -/
private def L (n : Nat) : loc := { filename := "t", lineno := n }

/-- A keyword/punctuator pre-token on line 1. -/
private def T (t : loc → token) : PreToken := .tok (t (L 1))

/-- An identifier pre-token on line 1. -/
private def N (id : String) : PreToken := .name id (L 1)

/-- Every identifier token of a classified stream, rendered `V:x` (variable),
    `T:x` (typedef name) or `O:x` (other); all other tokens dropped. -/
private def idClasses : Except String (List token) → Except String (List String)
  | .error e => .error e
  | .ok ts => .ok (ts.filterMap fun
      | .VAR_NAME (id, _) => some s!"V:{id}"
      | .TYPEDEF_NAME (id, _) => some s!"T:{id}"
      | .OTHER_NAME (id, _) => some s!"O:{id}"
      | _ => none)

/-- Classes of the identifiers of a whole program (lexer + pre-parser). -/
private def cls (text : String) : Except String (List String) :=
  idClasses (tokenize "t" text >>= classify)

/-- Does the pre-parser reject the program? -/
private def rejects (text : String) : Bool :=
  match tokenize "t" text >>= classify with
  | .error _ => true
  | .ok _ => false

-- NB: the *declared* name of a `typedef` is a `declarator_identifier`, so
-- it comes out as `VAR_NAME` (`direct_declarator: VAR_NAME` in the verified
-- grammar); only its later uses are `TYPEDEF_NAME`s.  Same in CompCert.

-- Hand-written token list: `typedef int T; T x;` — full output, incl. EOF
-- and pass-through of the other tokens.
#guard classify [T .TYPEDEF, T .INT, N "T", T .SEMICOLON, N "T", N "x", T .SEMICOLON,
                 .tok (.EOF ())] =
  .ok [.TYPEDEF (L 1), .INT (L 1), .VAR_NAME ("T", L 1), .SEMICOLON (L 1),
       .TYPEDEF_NAME ("T", L 1), .VAR_NAME ("x", L 1), .SEMICOLON (L 1), .EOF ()]

-- Without a trailing EOF pre-token, one is appended; an empty input is fine.
#guard classify [T .INT, N "x", T .SEMICOLON] =
  .ok [.INT (L 1), .VAR_NAME ("x", L 1), .SEMICOLON (L 1), .EOF ()]
#guard classify [] = .ok [.EOF ()]

-- Hand-written token list: shadowing in a block, `{ T T; }`.
#guard idClasses (classify [T .TYPEDEF, T .INT, N "T", T .SEMICOLON,
   T .VOID, N "f", T .LPAREN, T .VOID, T .RPAREN, T .LBRACE,
     N "T", N "T", T .SEMICOLON,        -- `T T;`  declares a variable T
     N "T", T .EQ, .tok (.CONSTANT (.CONST_INT "1", L 1)), T .SEMICOLON,
   T .RBRACE,
   N "T", N "y", T .SEMICOLON,          -- T is a typedef name again
   .tok (.EOF ())]) =
  .ok ["V:T", "V:f", "T:T", "V:T", "V:T", "T:T", "V:y"]

-- The same, end to end, plus a nested block and a redeclaration in the
-- enclosing scope after the inner one ends.
#guard cls "typedef int T; void f(void) { T T; T = 1; { T; } } T y;" =
  .ok ["V:T", "V:f", "T:T", "V:T", "V:T", "V:T", "T:T", "V:y"]

-- A typedef name in the declaration specifiers followed by the same name
-- as declarator: `T T;` at file scope, then `T` is a variable.
#guard cls "typedef int T; T T; int u = T;" = .ok ["V:T", "T:T", "V:T", "V:u", "V:T"]

-- Function parameter named like a typedef; the parameter scope ends with
-- the parameter list for a prototype, and covers the body for a definition.
#guard cls "typedef int T; int f(T T); int g(T x) { T y; return x + y; }" =
  .ok ["V:T", "V:f", "T:T", "V:T", "V:g", "T:T", "V:x", "T:T", "V:y", "V:x", "V:y"]
#guard cls "typedef int T; int f(T T) { return T; } T z;" =
  .ok ["V:T", "V:f", "T:T", "V:T", "V:T", "T:T", "V:z"]

-- Struct tags, member names and typedef names are different namespaces.
#guard cls "typedef struct T T; struct T { T *next; int T; }; T v; int i = v.T + v.next->T;" =
  .ok ["O:T", "V:T", "O:T", "T:T", "V:next", "V:T", "T:T", "V:v", "V:i", "V:v", "O:T",
       "V:v", "O:next", "O:T"]
#guard cls "struct s; union u { struct s *p; }; enum e { A, B = 3, C }; enum e x = B;" =
  .ok ["O:s", "O:u", "O:s", "V:p", "O:e", "V:A", "V:B", "V:C", "O:e", "V:x", "V:B"]

-- An enumeration constant shadows a typedef name from its own `=` on.
#guard cls "typedef int T; enum { T = 1, U = T }; int w = T;" =
  .ok ["V:T", "V:T", "V:U", "V:T", "V:w", "V:T"]

-- 6.7.7 6: `unsigned t:4` declares a member `t`; `const t:5` is unnamed.
#guard cls "typedef signed int t; struct tag { unsigned t:4; const t:5; };" =
  .ok ["V:t", "O:tag", "V:t", "T:t"]

-- `int f(int (t))` with `t` a typedef name: `t` is the type of the
-- parameter of the anonymous function parameter (lowPrec1); with `a` a
-- plain identifier it is the parameter name.
#guard cls "typedef int t; int f(int (t)); int g(int (a));" =
  .ok ["V:t", "V:f", "T:t", "V:g", "V:a"]

-- K&R definitions: identifier list, declaration list (which may use and
-- shadow typedef names); the typedef is visible again afterwards.
#guard cls "typedef int T; int f(a, b) int a; T b; { return a + b; } T q;" =
  .ok ["V:T", "V:f", "V:a", "V:b", "V:a", "T:T", "V:b", "V:a", "V:b", "T:T", "V:q"]
#guard cls "typedef int T; int f(a, T) int a; int T; { return a + T; } T q;" =
  .error "t:1: syntax error (pre-parser): unexpected typedef name, expected a variable name"
#guard cls "int f() { return 0; } int g(void);" = .ok ["V:f", "V:g"]

-- Labels and `goto` targets are `OTHER_NAME`s, even when named like a
-- typedef; `case`/`default` still work.
#guard cls "typedef int T; void f(int x) { T: switch (x) { case 1: goto T; default: x = sizeof(T); } }" =
  .ok ["V:T", "V:f", "V:x", "O:T", "V:x", "O:T", "V:x", "T:T"]

-- Block-scope typedef, restored at the end of the block; `for` header
-- declarations open a scope too.
#guard cls "int T; void f(void) { typedef int T; T a; for (T i = 0; i < a; i++) ; } int b = T;" =
  .ok ["V:T", "V:f", "V:T", "T:T", "V:a", "T:T", "V:i", "V:i", "V:a", "V:i", "V:b", "V:T"]

-- Expressions: casts, sizeof/_Alignof on types and objects, compound
-- literals, `_Generic`, `__builtin_offsetof`, `__builtin_va_arg`,
-- designated initializers, the conditional operator.
#guard cls "typedef int T; T t = (T) 1 + sizeof (T) + sizeof t + _Alignof(T);" =
  .ok ["V:T", "T:T", "V:t", "T:T", "T:T", "V:t", "T:T"]
#guard cls "typedef struct { int a, b; } S; S s = (S){ .b = 1, .a = 2 }; int x = (S){1}.a;" =
  .ok ["V:a", "V:b", "V:S", "T:S", "V:s", "T:S", "O:b", "O:a", "V:x", "T:S", "O:a"]
#guard cls "typedef int T; int x = _Generic(1, T: 1, default: 2); int y = __builtin_offsetof(struct s, m.n[1]);" =
  .ok ["V:T", "V:x", "T:T", "V:y", "O:s", "O:m", "O:n"]
#guard cls "void f(__builtin_va_list ap) { int x = __builtin_va_arg(ap, int); x = x ? x : -x; }" =
  .ok ["V:f", "T:__builtin_va_list", "V:ap", "V:x", "V:ap", "V:x", "V:x", "V:x", "V:x"]

-- Attributes: words are `OTHER_NAME`s; the first argument of a
-- `format`-style attribute is re-classified as a variable (even a typedef
-- name); `_Alignas` accepts a type or an expression; `__packed__`.
#guard cls "typedef int printf; int f(const char *, ...) __attribute__((format(printf, 1, 2), noreturn, unused));" =
  .ok ["V:printf", "V:f", "O:format", "V:printf", "O:noreturn", "O:unused"]
#guard cls "typedef int T; struct __attribute__((packed)) s { _Alignas(T) char c; _Alignas(8) T d; } __packed__(1);" =
  .ok ["V:T", "O:packed", "O:s", "T:T", "V:c", "T:T", "V:d"]
#guard cls "__attribute__((aligned(4))) int x __attribute__(()) = 1;" = .ok ["O:aligned", "V:x"]

-- asm statements: operand names are `OTHER_NAME`s, expressions are parsed.
#guard cls "void f(int a) { int r; __asm__ volatile (\"mov %1, %0\" : [out] \"=r\"(r) : [in] \"r\"(a) : \"memory\"); asm(\"nop\"); }" =
  .ok ["V:f", "V:a", "V:r", "O:out", "V:r", "O:in", "V:a"]

-- Nested declarators: function pointers, arrays, parameters of parameters;
-- the body of `g` sees the context of its innermost parameter list.
#guard cls "typedef int T; T (*fp)(T, int (*)(T)); int (*arr[3])[4]; int (*g(T x))(void) { return 0; }" =
  .ok ["V:T", "T:T", "V:fp", "T:T", "T:T", "V:arr", "V:g", "T:T", "V:x"]
#guard cls "typedef int T; int (*g(int T))(void) { return T; } T after;" =
  .ok ["V:T", "V:g", "V:T", "V:T", "T:T", "V:after"]

-- `_Static_assert`, `#pragma`, stray `;`, `extern`/`static`/`inline`.
#guard cls "_Static_assert(1, \"ok\"); ; extern int e; static inline int h(void) { _Static_assert(2, \"x\"); return e; }" =
  .ok ["V:e", "V:h", "V:e"]
#guard cls "#pragma pack(1)\nint x; void f(void) {\n#pragma foo\n x = 1; }" = .ok ["V:x", "V:f", "V:x"]

-- The dangling `else` and the `do`/`while` context handling.
#guard cls "void f(int a) { if (a) if (a) a = 1; else a = 2; do a--; while (a); while (a) {} }" =
  .ok ["V:f", "V:a", "V:a", "V:a", "V:a", "V:a", "V:a", "V:a", "V:a"]

-- Syntax errors are reported (a typedef name cannot be used as a value;
-- assignment to a cast; unbalanced input; unknown type name).
#guard rejects "typedef int T; int x = T;"
#guard rejects "int x; void f(void) { (int) x = 1; }"
#guard rejects "int f(void) {"
#guard rejects "int x; T y;"
#guard match tokenize "t" "int x = ;" with
  | .error _ => false
  | .ok tokens =>
      match classifyDetailed tokens with
      | .error error => error.tokenIndex == 3
      | .ok _ => false
#guard cls "typedef int T; int x = T;" = .error "t:1: syntax error (pre-parser): unexpected typedef name in expression"

end Tests

end LCC.Cparser.Preparser
