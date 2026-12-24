/-
  Phase 4 macro expansion. The replacement of a macro is rescanned along
  with the rest of the text, so the parenthesis and the arguments of a call
  may come after the replacement that has the name. Each token carries the
  macros whose replacement it comes from. A macro in its own replacement is
  refused, and so is the name of a function-like macro without a call. So
  the cases that C leaves open, where a call ends outside of the replacement
  of the same macro, do not occur. Definitions are checked separately by the
  directive interpreter.
-/
import LCC.Cparser.Preprocess.Tokens

namespace LCC.Cparser.Preprocess

inductive Macro where
  | object (body : Tokens)
  | function (params body : Tokens)
  deriving Repr, DecidableEq

abbrev Macros := List (String × Macro)

def compact (ts : Tokens) : Tokens := ts.filter (· != " ")
def trimLeft (ts : Tokens) : Tokens := ts.dropWhile (· == " ")
def trimmed (ts : Tokens) : Tokens := (trimLeft (trimLeft ts).reverse).reverse

/-- Supported ordinary tokens. Reject hash operators, special preprocessor
    operators and context-dependent builtins that cannot be resolved here. -/
def ordinaryToken (t : String) : Bool :=
  !["#", "##", "%:", "%:%:", "_Pragma", "__FILE__", "__LINE__", "__DATE__",
    "__TIME__", "__COUNTER__", "__INCLUDE_LEVEL__", "__BASE_FILE__", "__TIMESTAMP__",
    "__VA_ARGS__", "__VA_OPT__"].contains t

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

/-- A macro may be defined again in the same way, up to the amount of white space. -/
def Macro.same : Macro → Macro → Bool
  | .object a, .object b => squeeze false a == squeeze false b
  | .function ps a, .function qs b => ps == qs && squeeze false a == squeeze false b
  | _, _ => false

/-! ## Replacement lists -/

/-- What `##` joins: a token of the list, an argument, or its spelling. -/
inductive Operand where
  | token (t : String)
  | formal (x : String)
  | quote (x : String)
  deriving Repr, DecidableEq

inductive Item where
  | space
  | paste
  | operand (o : Operand)
  deriving Repr, DecidableEq

/-- The flag says that the last token was `#`, which needs a parameter.
    Tokens without a meaning here, such as `_Pragma`, only matter in the text. -/
def items (params : Tokens) : Bool → Tokens → Option (List Item)
  | hash, [] => if hash then none else some []
  | true, t :: ts =>
    if t == " " then items params true ts
    else if params.contains t then (items params false ts).map (.operand (.quote t) :: ·)
    else none
  | false, t :: ts =>
    if t == " " then (items params false ts).map (.space :: ·)
    else if t == "##" || t == "%:%:" then (items params false ts).map (.paste :: ·)
    else if t == "#" || t == "%:" then items params true ts
    else if params.contains t then (items params false ts).map (.operand (.formal t) :: ·)
    else if t == "__VA_ARGS__" || t == "__VA_OPT__" then none
    else (items params false ts).map (.operand (.token t) :: ·)

/-- `x ## y ## …` is one piece, with the white space next to the operators. -/
inductive Piece where
  | space
  | chain (first : Operand) (rest : List Operand)
  deriving Repr, DecidableEq

/-- The flag says that the list starts with the operator, whose left operand
    is still missing. -/
def chains : List Item → Option (Bool × List Piece)
  | [] => some (false, [])
  | .space :: is => (chains is).map fun
    | (true, ps) => (true, ps)
    | (false, ps) => (false, .space :: ps)
  | .paste :: is => (chains is).bind fun
    | (true, _) => none
    | (false, ps) => match ps.dropWhile (· == .space) with
      | .chain o os :: ps => some (true, .chain o os :: ps)
      | _ => none
  | .operand o :: is => (chains is).map fun
    | (true, .chain o' os :: ps) => (false, .chain o (o' :: os) :: ps)
    | (_, ps) => (false, .chain o [] :: ps)

/-- The grammar of replacement lists. An object-like macro has no parameters. -/
def pieces (params body : Tokens) : Option (List Piece) :=
  (items params false body).bind fun is => (chains is).bind fun
    | (true, _) => none
    | (false, ps) => some ps

/-- The parameters whose argument is expanded, as they are not operands. -/
def plain (ps : List Piece) : Tokens :=
  ps.filterMap fun
    | .chain (.formal x) [] => some x
    | _ => none

/-! ## Tokens in the course of the expansion -/

/-- Tokens, each with the macros from whose replacement it comes. -/
abbrev Marked := List (String × Tokens)
abbrev Args := List Marked

def mark (off : Tokens) (ts : Tokens) : Marked := ts.map (·, off)
def spell (ts : Marked) : Tokens := ts.map (·.1)

namespace Marked
def add (off : Tokens) (ts : Marked) : Marked := ts.map fun t => (t.1, t.2 ++ off)
def trimLeft (ts : Marked) : Marked := ts.dropWhile (·.1 == " ")
def trimmed (ts : Marked) : Marked := (trimLeft (trimLeft ts).reverse).reverse
end Marked

/-- Consume the input after the opening parenthesis. A comma separates
    arguments only outside nested parentheses. Empty parentheses yield
    one empty argument, adjusted for a nullary definition below. -/
def arguments (depth : Nat) (cur : Marked) (done : Args) :
    Marked → Option (Args × Marked)
  | [] => none
  | t :: ts =>
    if t.1 == "(" then arguments (depth + 1) (t :: cur) done ts
    else if t.1 == ")" then
      match depth with
      | 0 => some ((cur.reverse :: done).reverse, ts)
      | n+1 => arguments n (t :: cur) done ts
    else if t.1 == "," && depth == 0 then arguments 0 [] (cur.reverse :: done) ts
    else arguments depth (t :: cur) done ts

/-- A final __VA_ARGS__ binding collects all trailing actual arguments
    with their commas. Before C23 the variadic group cannot be omitted.
    A short list therefore stays short and fails the arity check. -/
def actuals (params : Tokens) (raw : Args) : Args :=
  if params.isEmpty && raw.map Marked.trimmed == [[]] then []
  else if params.getLast? == some "__VA_ARGS__" && params.length ≤ raw.length then
    let fixed := params.length - 1
    (raw.take fixed).map Marked.trimmed ++
      [Marked.trimmed (List.intercalate [(",", [])] (raw.drop fixed))]
  else raw.map Marked.trimmed

/-! ## Replacement -/

/-- Parameters with their arguments. -/
abbrev Bindings := List (String × Marked)

/-- Operands of `##` are not expanded. -/
def Operand.raw (args : Bindings) : Operand → Option Marked
  | .token t => some [(t, [])]
  | .formal x => args.lookup x
  | .quote x => (args.lookup x).map fun a => [(stringize (spell a), [])]

/-- The result of `##` must be one token. -/
def single (t : String) : Bool := tokens (t ++ "\n") == some [t, "\n"]

/-- Paste the last token of a list to the first of another. An empty
    operand changes nothing. -/
def join : Marked → Marked → Option Marked
  | [], r => some r
  | [x], [] => some [x]
  | [x], y :: r => if single (x.1 ++ y.1) then some ((x.1 ++ y.1, x.2 ++ y.2) :: r) else none
  | x :: y :: l, r => (join (y :: l) r).map (x :: ·)

/-- From left to right. C leaves the order open, and this is that of gcc. -/
def joinAll (args : Bindings) (l : Marked) : List Operand → Option Marked
  | [] => some l
  | o :: os => (o.raw args).bind fun r => (join l r).bind fun l => joinAll args l os

/-- One simultaneous substitution. `values` has the expanded arguments. -/
def replace (args values : Bindings) : List Piece → Option Marked
  | [] => some []
  | .space :: ps => (replace args values ps).map ((" ", []) :: ·)
  | .chain (.formal x) [] :: ps =>
    (values.lookup x).bind fun v => (replace args values ps).map (v ++ ·)
  | .chain o os :: ps =>
    (o.raw args).bind fun l => (joinAll args l os).bind fun v => (replace args values ps).map (v ++ ·)

/-- A bare function-like macro supplied as a whole argument has no
    following opening parenthesis during argument prescan. Its first
    invocation can occur later, while rescanning the substituted body. -/
def forwarded (defs : Macros) : Marked → Bool
  | [(name, off)] => ordinaryToken name && !off.contains name &&
      match defs.lookup name with
      | some (.function ..) => true
      | _ => false
  | _ => false

mutual
  /-- Fuel bounds the number of tokens and of replacements. Exhaustion and
      unsupported contexts reject the translation unit. -/
  def rescan (defs : Macros) : Nat → Marked → Option Marked
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel + 1, (t, off) :: ts => do
      guard (ordinaryToken t)
      match defs.lookup t with
      | none => return (t, off) :: (← rescan defs fuel ts)
      | some (.object body) =>
        guard (!off.contains t)
        let new ← replace [] [] (← pieces [] body)
        rescan defs fuel (Marked.add (t :: off) new ++ ts)
      | some (.function params body) =>
        guard (!off.contains t)
        let ("(", _) :: rest := Marked.trimLeft ts | none
        let (raw, tail) ← arguments 0 [] [] rest
        let args := actuals params raw
        guard (args.length == params.length)
        let ps ← pieces params body
        let values ← prescan defs fuel (plain ps) (params.zip args)
        let new ← replace (params.zip args) values ps
        rescan defs fuel (Marked.add (t :: off) new ++ tail)

  /-- Expand the arguments of the parameters in `used`, each on its own. -/
  def prescan (defs : Macros) : Nat → Tokens → Bindings → Option Bindings
    | _, _, [] => some []
    | 0, _, _ :: _ => none
    | fuel + 1, used, (x, arg) :: args =>
      if used.contains x then do
        let value ← (if forwarded defs arg then some arg else rescan defs fuel arg)
        return (x, value) :: (← prescan defs fuel used args)
      else prescan defs fuel used args
end

/-- The expansion of a text of which nothing is the replacement of a macro in `off`. -/
def expand (defs : Macros) (off : Tokens) (fuel : Nat) (ts : Tokens) : Option Tokens :=
  (rescan defs fuel (mark off ts)).map spell

end LCC.Cparser.Preprocess
