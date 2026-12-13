/-
  Phase 4 macro expansion. Ordinary substitution uses expanded arguments,
  then rescans the replacement. This subset rejects recursion and calls
  straddling a line or a replacement boundary. Raw hash-operator
  arguments are handled before ordinary argument prescan. Definitions are
  checked separately by the directive interpreter.
-/
import LCC.Cparser.Preprocess.Tokens

namespace LCC.Cparser.Preprocess

inductive Macro where
  | object (body : Tokens)
  | function (params body : Tokens)
  deriving Repr, DecidableEq

abbrev Macros := List (String × Macro)
abbrev Args := List Tokens

def compact (ts : Tokens) : Tokens := ts.filter (· != " ")
def trimLeft (ts : Tokens) : Tokens := ts.dropWhile (· == " ")
def trimmed (ts : Tokens) : Tokens := (trimLeft (trimLeft ts).reverse).reverse

/-- Consume the input after the opening parenthesis. A comma separates
    arguments only outside nested parentheses. Empty parentheses yield
    one empty argument, adjusted for a nullary definition below. -/
def arguments (depth : Nat) (cur : Tokens) (done : Args) :
    Tokens → Option (Args × Tokens)
  | [] => none
  | t :: ts =>
    if t == "(" then arguments (depth + 1) (t :: cur) done ts
    else if t == ")" then
      match depth with
      | 0 => some ((cur.reverse :: done).reverse, ts)
      | n+1 => arguments n (t :: cur) done ts
    else if t == "," && depth == 0 then arguments 0 [] (cur.reverse :: done) ts
    else arguments depth (t :: cur) done ts

/-- A final __VA_ARGS__ binding collects all trailing actual arguments
    with their commas. Before C23 the variadic group cannot be omitted.
    A short list therefore stays short and fails the arity check. -/
def actuals (params : Tokens) (raw : Args) : Args :=
  if params.isEmpty && raw.map trimmed == [[]] then []
  else if params.getLast? == some "__VA_ARGS__" && params.length ≤ raw.length then
    let fixed := params.length - 1
    (raw.take fixed).map trimmed ++ [trimmed (List.intercalate [","] (raw.drop fixed))]
  else raw.map trimmed

/-- One simultaneous substitution. Tokens inserted for a parameter are
    not themselves treated as parameter names. -/
def substitute (params : Tokens) (values : Args) (body : Tokens) : Tokens :=
  let bindings := params.zip values
  body.flatMap fun tok => (bindings.lookup tok).getD [tok]

/-- Supported ordinary tokens. Reject hash operators, special preprocessor
    operators and context-dependent builtins that cannot be resolved here. -/
def ordinaryToken (t : String) : Bool :=
  !["#", "##", "%:", "%:%:", "_Pragma", "__FILE__", "__LINE__", "__DATE__",
    "__TIME__", "__COUNTER__", "__INCLUDE_LEVEL__", "__BASE_FILE__", "__TIMESTAMP__",
    "__VA_ARGS__", "__VA_OPT__"].contains t

/-- Restricted replacement-list grammar. Hash operators are supported
    only in a body consisting solely of a unary stringization or a binary
    paste of the two corresponding formals. -/
inductive Form where
  | ordinary
  | quote
  | paste
  | unsupported
  deriving Repr, DecidableEq

def form (params body : Tokens) : Form :=
  if body.all (fun t => ordinaryToken t ||
      (params.getLast? == some "__VA_ARGS__" && t == "__VA_ARGS__")) then .ordinary
  else match params, compact body with
  | [x], [op, y] =>
    if (op == "#" || op == "%:") && x == y then .quote else .unsupported
  | [x, y], [l, op, r] =>
    if (op == "##" || op == "%:%:") && x == l && y == r then .paste else .unsupported
  | _, _ => .unsupported

/-- Restrict paste operands to identifiers or all-digit tokens. -/
def atom (t : String) : Bool :=
  identifier t || (!t.isEmpty && t.toList.all Char.isDigit)

def quoted (t : String) : String := "\"" ++ t ++ "\""

/-- Retain whitespace through ordinary substitution and argument prescan,
    then collapse each interior run to one space for stringizing. -/
def squeeze (gap : Bool) : Tokens → Tokens
  | [] => []
  | t :: ts =>
    if t == " " then
      if gap then squeeze true ts else t :: squeeze true ts
    else t :: squeeze false ts

/-- Backslashes and double quotes in literal tokens must be escaped. -/
def escape : Chars → Chars
  | [] => []
  | c :: cs =>
    if c == '"' || c == '\\' then '\\' :: c :: escape cs
    else c :: escape cs

def stringize (arg : Tokens) : String :=
  quoted (String.ofList (escape (String.join (squeeze false (trimmed arg))).toList))

/-- A raw operation consumes its unexpanded operands. The ordinary
    substitution phase then sees zero arguments and a singleton body. -/
def prepare (params body : Tokens) (args : Args) : Option (Args × Tokens) :=
  match form params body, args with
  | .ordinary, _ => some (args, body)
  | .quote, [arg] => some ([], [stringize arg])
  | .paste, [[x], [y]] =>
    if atom x && atom y && identifier (x ++ y) then some ([], [x ++ y]) else none
  | _, _ => none

/-- A bare function-like macro supplied as a whole argument has no
    following opening parenthesis during argument prescan. Its first
    invocation can occur later, while rescanning the substituted body. -/
def forwarded (defs : Macros) (off : Tokens) : Tokens → Bool
  | [name] => ordinaryToken name && !off.contains name &&
      match defs.lookup name with
      | some (.function ..) => true
      | _ => false
  | _ => false

mutual
  /-- Fuel bounds derivation height. Exhaustion and unsupported expansion
      contexts reject the translation unit. -/
  def expand (defs : Macros) (disabled : Tokens) : Nat → Tokens → Option Tokens
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel + 1, t :: ts => do
      guard (ordinaryToken t && !disabled.contains t)
      match defs.lookup t with
      | none => return t :: (← expand defs disabled fuel ts)
      | some (.object body) =>
        let replacement ← expand defs (t :: disabled) fuel body
        return replacement ++ (← expand defs disabled fuel ts)
      | some (.function params body) =>
        let "(" :: rest := trimLeft ts | none
        let (raw, tail) ← arguments 0 [] [] rest
        let args := actuals params raw
        guard (args.length == params.length)
        let (pending, template) ← prepare params body args
        let values ← expandArgs defs disabled fuel pending
        let replacement ← expand defs (t :: disabled) fuel (substitute params values template)
        return replacement ++ (← expand defs disabled fuel tail)

  def expandArgs (defs : Macros) (disabled : Tokens) : Nat → Args → Option Args
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel + 1, arg :: args => do
      let value ← (if forwarded defs disabled arg then some arg else expand defs disabled fuel arg)
      return value :: (← expandArgs defs disabled fuel args)
end

end LCC.Cparser.Preprocess
