/-
  Phase 4 macro expansion. The replacement of a macro is rescanned along
  with the rest of the text, so the parenthesis and the arguments of a call
  may come after the replacement that has the name. Each token carries the
  macros in whose replacement it is, and none of them is replaced again.
  C leaves open whether a call is in a replacement that has its name but not
  its end (C11 6.10.3.4 p. 4). A text whose result depends on this is
  refused. Definitions are checked separately by the directive interpreter.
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

/-- The place of a token in a source. The name of the file can be unknown. -/
structure Place where
  file : Option String
  line : Nat
  deriving Repr, DecidableEq

/-- The macros in whose replacement a token is: certainly, or in one of the
    readings of C. The certain ones are in both lists. A token of a source has
    its own place, and one of a replacement list that of the name in the
    source that was replaced. -/
structure Marks where
  sure : Tokens
  maybe : Tokens
  place : Option Place
  deriving Repr, DecidableEq

def Marks.none : Marks := ⟨[], [], .none⟩

/-- For a token that comes into a replacement. -/
def Marks.both (a b : Marks) : Marks := ⟨a.sure ++ b.sure, a.maybe ++ b.maybe, a.place.or b.place⟩

/-- For a call from the name to the closing parenthesis, and for a token
    made of two. -/
def Marks.meet (a b : Marks) : Marks :=
  ⟨a.sure.filter b.sure.contains, a.maybe ++ b.maybe, a.place.or b.place⟩

/-- For the replacement of `t`. -/
def Marks.enter (t : String) (a : Marks) : Marks := ⟨t :: a.sure, t :: a.maybe, a.place⟩

/-- What `__LINE__` and `__FILE__` stand for. In a call that goes over
    several lines, C leaves open which of them it is. This is the choice of
    gcc: the line of the name of the macro, or of the token itself if it is in
    an argument. -/
def Marks.here (a : Marks) (t : String) : Option String :=
  a.place.bind fun p =>
    if t == "__LINE__" then some (toString p.line)
    else if t == "__FILE__" then p.file.map fun f => quoted (String.ofList (escape f.toList))
    else .none

/-- The tokens of a text in the course of its expansion. -/
abbrev Marked := List (String × Marks)
abbrev Args := List Marked

def mark (off : Tokens) (ts : Tokens) : Marked := ts.map (·, ⟨off, off, .none⟩)
def spell (ts : Marked) : Tokens := ts.map (·.1)

namespace Marked
def add (off : Marks) (ts : Marked) : Marked := ts.map fun t => (t.1, t.2.both off)
def trimLeft (ts : Marked) : Marked := ts.dropWhile (·.1 == " ")
def trimmed (ts : Marked) : Marked := (trimLeft (trimLeft ts).reverse).reverse
end Marked

/-- Consume the input after the opening parenthesis. A comma separates
    arguments only outside nested parentheses. Empty parentheses yield
    one empty argument, adjusted for a nullary definition below. The marks
    are those of the closing parenthesis. -/
def arguments (depth : Nat) (cur : Marked) (done : Args) :
    Marked → Option (Args × Marks × Marked)
  | [] => none
  | t :: ts =>
    if t.1 == "(" then arguments (depth + 1) (t :: cur) done ts
    else if t.1 == ")" then
      match depth with
      | 0 => some ((cur.reverse :: done).reverse, t.2, ts)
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
      [Marked.trimmed (List.intercalate [(",", Marks.none)] (raw.drop fixed))]
  else raw.map Marked.trimmed

/-! ## Replacement -/

/-- Parameters with their arguments. -/
abbrev Bindings := List (String × Marked)

/-- Operands of `##` are not expanded. -/
def Operand.raw (args : Bindings) : Operand → Option Marked
  | .token t => some [(t, .none)]
  | .formal x => args.lookup x
  | .quote x => (args.lookup x).map fun a => [(stringize (spell a), .none)]

/-- The result of `##` must be one token. -/
def single (t : String) : Bool := tokens (t ++ "\n") == some [t, "\n"]

/-- Paste the last token of a list to the first of another. An empty
    operand changes nothing. -/
def join : Marked → Marked → Option Marked
  | [], r => some r
  | [x], [] => some [x]
  | [x], y :: r => if single (x.1 ++ y.1) then some ((x.1 ++ y.1, x.2.meet y.2) :: r) else none
  | x :: y :: l, r => (join (y :: l) r).map (x :: ·)

/-- From left to right. C leaves the order open, and this is that of gcc. -/
def joinAll (args : Bindings) (l : Marked) : List Operand → Option Marked
  | [] => some l
  | o :: os => (o.raw args).bind fun r => (join l r).bind fun l => joinAll args l os

/-- One simultaneous substitution. `values` has the expanded arguments. -/
def replace (args values : Bindings) : List Piece → Option Marked
  | [] => some []
  | .space :: ps => (replace args values ps).map ((" ", .none) :: ·)
  | .chain (.formal x) [] :: ps =>
    (values.lookup x).bind fun v => (replace args values ps).map (v ++ ·)
  | .chain o os :: ps =>
    (o.raw args).bind fun l => (joinAll args l os).bind fun v => (replace args values ps).map (v ++ ·)

mutual
  /-- Fuel bounds the number of tokens and of replacements. Exhaustion and
      unsupported contexts reject the translation unit. The name of a macro
      stays in the text if the token is in a replacement of the macro, or if
      the macro is function-like and no parenthesis follows. -/
  def rescan (defs : Macros) : Nat → Marked → Option Marked
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel + 1, (t, off) :: ts => do
      if let some s := off.here t then
        guard (ordinaryToken s && (defs.lookup s).isNone)
        return (s, off) :: (← rescan defs fuel ts)
      guard (ordinaryToken t)
      match defs.lookup t with
      | none => return (t, off) :: (← rescan defs fuel ts)
      | some m =>
        if off.sure.contains t then return (t, off) :: (← rescan defs fuel ts)
        match m with
        | .object body =>
          guard (!off.maybe.contains t)
          let new ← replace [] [] (← pieces [] body)
          rescan defs fuel (Marked.add (off.enter t) new ++ ts)
        | .function params body =>
          match Marked.trimLeft ts with
          | ("(", _) :: rest =>
            guard (!off.maybe.contains t)
            let (raw, last, tail) ← arguments 0 [] [] rest
            let args := actuals params raw
            guard (args.length == params.length)
            let ps ← pieces params body
            let values ← prescan defs fuel (plain ps) (params.zip args)
            let new ← replace (params.zip args) values ps
            rescan defs fuel (Marked.add ((off.meet last).enter t) new ++ tail)
          | _ => return (t, off) :: (← rescan defs fuel ts)

  /-- Expand the arguments of the parameters in `used`, each on its own. -/
  def prescan (defs : Macros) : Nat → Tokens → Bindings → Option Bindings
    | _, _, [] => some []
    | 0, _, _ :: _ => none
    | fuel + 1, used, (x, arg) :: args =>
      if used.contains x then do
        let value ← rescan defs fuel arg
        return (x, value) :: (← prescan defs fuel used args)
      else prescan defs fuel used args
end

/-- The expansion of a text of which nothing is in a replacement except of
    the macros in `off`. No name of a macro may be left. -/
def expand (defs : Macros) (off : Tokens) (fuel : Nat) (ts : Tokens) : Option Tokens :=
  (rescan defs fuel (mark off ts)).bind fun v =>
    if v.all fun t => (defs.lookup t.1).isNone then some (spell v) else none

end LCC.Cparser.Preprocess
