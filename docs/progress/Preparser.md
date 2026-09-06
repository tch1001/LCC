# `LCC/Cparser/Preparser.lean` — port of `cparser/pre_parser.mly` (+ `Lexer.mll` contexts)

Status: **green** (`lake build LCC.Cparser.Preparser`, Lean 4.32.1), no
`sorry`/`axiom`/`native_decide`/`bv_decide`; the mutually recursive
grammar is kernel-checked with explicit fuel.  Unverified glue (CompCert's
pre-parser is unverified OCaml too).
Not yet imported from `LCC.lean`; add `import LCC.Cparser.Preparser` after
`import LCC.Cparser.Lexer`.

## API

```lean
namespace LCC.Cparser.Preparser
def classify : List PreToken → Except String (List LCC.Cparser.Parser.token)
```

`classify (tokenize file text)` turns the lexer's `PreToken`s (identifiers
unclassified as `PreToken.name id loc`) into the token list expected by the
verified LR(1) parser `LCC.Cparser.Parser.translation_unit_file`: every
identifier becomes `VAR_NAME` / `TYPEDEF_NAME` / `OTHER_NAME`; all other
tokens pass through unchanged; the list ends with `EOF ()`.  Errors are
`file:line: syntax error (pre-parser): …`.  String literals are *not*
concatenated (that is `Lexer.concatStringLiterals`, to be applied by the
driver on the result, as `Lexer.tokens_stream` does in OCaml).

## Approach

CompCert's `pre_parser.mly` is a menhir LR(1) grammar for the whole C
language whose only purpose is its semantic actions: `set_id_type` (patch
the classification cell of an identifier token), `declare_varname` /
`declare_typename` (update the set of typedef names, `Lexer.types_context`)
and `save_context` (capture the set for later restoration).  The lexer
emits every identifier as `PRE_NAME` followed by `VAR_NAME`/`TYPEDEF_NAME`
computed from the context *when the parser asks for the second token*, so
that reductions triggered by the `PRE_NAME` lookahead run first.

The Lean port is a recursive-descent transcription of that grammar
(`mutual` block of fuel-indexed definitions, one per nonterminal, each
doc-commented with the rule it transcribes) over a state
`St = {input, out, ctx}`:

- Every grammar definition pattern-matches its `Nat` fuel argument.  The
  successor branch passes the predecessor to recursive nonterminals, so Lean's
  kernel checks termination without `partial`.  `classify` supplies
  `1024 * (input length + 1)` fuel; exhaustion is a located pre-parser
  error rather than nontermination.

- `ctx : Std.HashSet String` is `types_context`; `saveCtx`/`restoreCtx`
  are `save_context ()` and the closure it returns; `declareVarname` /
  `declareTypename` are `SSet.remove`/`SSet.add`.
- `peek`/`peek2` look at the *raw* kind of the next token(s) (an identifier
  is `TK.NAME`) and are used where the LR parser only needs a punctuator or
  keyword; `peekC` is the OCaml `lexer`'s `Some id` branch — it classifies
  the head identifier with the current context and memoizes the result in
  the input.  `peekC` is called exactly where the LR parser would consume
  the second token of the `PRE_NAME` pair, i.e. after the context updates
  that the OCaml actions perform on the `PRE_NAME` lookahead.
- `next` emits the (classified) head token into `out : Array token` and
  returns its index; `IdRef` (`{id, loc, idx}`) is the OCaml
  `identifier_type ref` and `setIdType` re-writes that slot
  (`OtherId` for tags, members, labels, attribute words, asm operand
  names; `VarId` for redeclared typedef names, enumeration constants and
  the GCC `format(printf, …)` attribute argument).
- Every LR decision that depends on the class of an identifier (typedef
  name vs. variable) is taken with `peekC`; every decision the LR parser
  takes by precedence (`lowPrec1` for `int f(int (t))`, the dangling
  `else`) is hard-wired in the corresponding function.

## Nonterminal → function coverage

| `pre_parser.mly` | `Preparser.lean` |
|---|---|
| `typedef_name`, `var_name`, `general_identifier`, `other_identifier`, `declarator_identifier` | `typedefName`, `varName`, `generalIdentifier`, `otherIdentifier`; `declarator_identifier` inlined in `directDeclarator` |
| `string_literals_list` | `stringLiteralsList` |
| `save_context`, `declare_varname(_)`, `declare_typename(_)` | `saveCtx`/`restoreCtx`, `declareVarname`, `declareTypename` (called at the same points) |
| `primary_expression`, `generic_selection`, `generic_assoc_list`, `generic_association` | `primaryExpression`, `genericSelection` (assoc list inlined) |
| `postfix_expression`, `argument_expression_list` | `postfixExpression` + `postfixSuffixes` + `compoundLiteralBody`, `argumentExpressionList` |
| `unary_expression`, `unary_operator`, `cast_expression` | `unaryExpression`, `TK.isUnaryOp`, `castExpression` |
| `multiplicative_expression` … `logical_or_expression` (+ `*_operator`) | `binaryLevel` instantiated per level |
| `conditional_expression`, `assignment_expression`, `assignment_operator`, `expression`, `constant_expression` | `conditionalExpression`, `assignmentExpression`, `TK.isAssignOp`, `expression`, `constantExpression` |
| `declaration(_)`, `init_declarator_list`, `init_declarator`, `typedef_declarator_list`, `typedef_declarator` | `declaration`, `initDeclaratorListTail`, `initDeclarator`, `typedefDeclaratorListOpt`, `typedefDeclarator` |
| `storage_class_specifier_no_typedef`, `declaration_specifier_no_type`, `declaration_specifier_no_typedef_name`, `type_specifier_no_typedef_name`, `type_qualifier(_noattr)`, `function_specifier` | `TK.isStorageNoTypedef`, `TK.isDeclSpecNoType`, `TK.isTypeKeyword`, `TK.isTypeSpecNoTypedefName`, `TK.isTypeQualNoattr`, `TK.isFunSpec` |
| `declaration_specifiers(_)`, `declaration_specifiers_typedef`, `specifier_qualifier_list(_)`, `specifier_qualifier_no_typedef_name` | `declarationSpecifiers allowTypedef allowStorage` (one loop enforcing the "one type; nothing after a typedef name" constraint; returns whether `TYPEDEF` was seen) |
| `struct_or_union_specifier`, `struct_or_union`, `struct_declaration_list`, `struct_declaration`, `struct_declarator_list`, `struct_declarator` | `structOrUnionSpecifier`, `structDeclarationList`, `structDeclaration`, `structDeclarator` |
| `enum_specifier`, `enumerator_list`, `enumerator`, `enumeration_constant` | `enumSpecifier`, `enumeratorList`, `enumerator` |
| `attribute_specifier_list`, `attribute_specifier`, `gcc_attribute_list`, `gcc_attribute`, `gcc_attribute_word` | `attributeSpecifierList`, `attributeSpecifier`, `gccAttributeList`, `gccAttribute` |
| `static_assert_declaration` | `staticAssertDeclaration` |
| `low_prec`, `declarator_identifier` | the `mode.allowAbstract && (k2 == RPAREN ‖ k2.startsDeclSpecs)` test in `directDeclarator` |
| `declarator`, `declarator_noattrend`, `direct_declarator`, `abstract_declarator(_)`, `direct_abstract_declarator` | `declarator mode`, `declaratorNoattrend mode`, `directDeclarator mode` (`DeclMode` = which family is live: `declOnly`, `param`, `abstractOnly`) |
| `pointer`, `pointer1`, `type_qualifier_list` | `pointerOpt`, `typeQualifierListOpt` |
| array suffixes of `direct_(abstract_)declarator` | `arraySuffix` |
| `context_parameter_type_list`, `parameter_type_list`, `parameter_list`, `parameter_declaration`, `identifier_list` | `contextParameterTypeList`, `parameterTypeList`, `parameterDeclaration`, `identifierList` |
| `type_name` | `typeName` |
| `c_initializer`, `initializer_list`, `designation`, `designator_list`, `designator` | `cInitializer`, `initializerList`, `designation`, `designator` |
| `statement`, `labeled_statement`, `expression_statement`, `selection_statement`, `ifelse_statement1`, `iteration_statement`, `do_statement1`, `jump_statement` | `statement` (one `match`) |
| `compound_statement`, `block_item_list`, `block_item` | `compoundStatement`, `blockItem` |
| `for_statement_header` | `forStatementHeader` |
| `asm_statement`, `asm_attributes`, `asm_arguments`, `asm_operands(_ne)`, `asm_operand`, `asm_op_name`, `asm_flags` | `asmStatement`, `asmArguments`, `asmOperands`, `asmFlags` |
| `translation_unit_file`, `translation_item`, `external_declaration` | `translationUnitFile`, `translationItem` |
| `kr_param_declaration`, `declaration_list` | `krParamDeclaration`, `declarationList` |
| `function_definition1`, `function_definition`, `fun_declarator_ctx` | `translationItem` (shared prefix with `declaration`) + `functionBody`, `DeclKind` (`ident`/`other`/`fn ctx`/`krfun ids`) |
| `Lexer.init_ctx`, `types_context`, `lexer` (`PRE_NAME` protocol), `tokens_stream` (classification replay) | `initCtx`/`builtinTypedefs`, `St.ctx`, `peekC`, `classify` |

## Deviations

- **Recursive descent instead of LR(1).**  Where menhir decides by
  lookahead, the port peeks (raw `peek`/`peek2`, or `peekC` when the class
  of an identifier matters).  Two places need a 2-token lookahead: a label
  (`name COLON` at statement start, incl. typedef names) and nothing else.
- **`declaration` vs `function_definition`** (which share
  `declaration_specifiers declare_varname(declarator_noattrend)`) are
  merged in `translationItem`: after the first declarator, `{` (possibly
  after attributes) → body; a token starting a `kr_param_declaration`
  (checked with `peekC`, so a typedef name counts) → K&R list then body;
  anything else → the rest of an `init_declarator_list`.
- **`assignment_expression: unary_expression assignment_operator …`** is
  checked by threading a Boolean "the expression parsed so far is a
  `unary_expression`" through the binary levels (`castExpression` returns
  `false` after a real cast); an assignment to a non-unary expression is a
  syntax error, as in the LR grammar.
- **Compound literals** `(T){…}` are recognized in `postfixExpression`,
  `castExpression` and after `sizeof (T)`, where the LR automaton shifts
  `LBRACE` rather than reducing.
- **`builtinTypedefs`** is the x86 `CBuiltins.builtin_typedefs`
  (`__builtin_va_list`) hard-coded, since `Machine`/`CBuiltins` are not
  wired into a driver yet.
- **Errors** are strings `file:line: syntax error (pre-parser): …` (no
  `ErrorReports` explanations, no `Diagnostics`).
- String-literal concatenation is left to the driver
  (`Lexer.concatStringLiterals`).

## Tests

`section Tests` at the end of the file (`#guard`s, no `native_decide`):
hand-written token lists (helpers `L`, `T`, `N`) and end-to-end
`classify (tokenize …)` on small programs, checked through `idClasses`,
which renders every identifier token as `V:x` / `T:x` / `O:x` (see the
file for the list: shadowing `typedef int T; … { T T; }`, a parameter
named like a typedef, struct tags/members vs typedef names, enumeration
constants, K&R definitions, `int f(int (t))`, labels, `goto`, attributes,
`_Generic`, `asm`, `for` declarations, `sizeof`/casts/compound literals,
error cases).

## Gotchas

- `/-! … -/` module docs are commands and cannot appear inside a `mutual`
  block (this was the "invalid mutual block" error): use `-- …` comments.
- `translationUnitFile` takes an explicit fuel argument; the public
  `classify` wrapper supplies it before calling `StateT.run`.
- `save_context` in `function_definition1`'s K&R alternative is taken
  *before* `declaration_list` (whose `init_declarator`s `declare_varname`
  the parameters); the body restores it, so `functionBody` takes the
  context as an argument rather than saving it itself.
- `peekC` memoizes the classification in the input list: never call it
  before the context updates the OCaml actions perform on the `PRE_NAME`
  lookahead (e.g. `declareVarname` of an `init_declarator` runs before the
  initializer's first identifier is looked at).
