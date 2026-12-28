/-
  Phase 4 line grammar and local directive execution. The include action
  is discharged by the file interpreter. Header names are keys in an
  explicit environment, never filesystem requests.
-/
import LCC.Cparser.Preprocess.Expression

namespace LCC.Cparser.Preprocess

def parameters (ts : Tokens) : Option Tokens := do
  if ts.isEmpty then return []
  let params ← (ts.splitOn ",").mapM fun
    | ["..."] => some "__VA_ARGS__"
    | [name] => if macroName name then some name else none
    | _ => none
  guard (params.eraseDups == params)
  guard (!params.dropLast.contains "__VA_ARGS__")
  return params

/-- GNU C: in `#define f(a, rest...)` the variable arguments have the name
    `rest`. This is `#define f(a, ...)` with `__VA_ARGS__` for `rest` in the
    replacement list, where `__VA_ARGS__` itself may then not occur. -/
def named (formals body : Tokens) : Option (Tokens × Tokens) :=
  match formals.reverse with
  | "..." :: name :: before =>
    if name == "," then some (formals, body)
    else if macroName name && !before.contains name && !body.contains "__VA_ARGS__" then
      some (("..." :: before).reverse, body.map fun t => if t == name then "__VA_ARGS__" else t)
    else none
  | _ => some (formals, body)

/-- Whitespace immediately after the macro name distinguishes an object
    replacement starting with '(' from a function parameter list. -/
def definition (afterName : Tokens) : Option Macro := do
  match afterName with
  | [] => return .object []
  | " " :: ts =>
    let body := trimmed ts
    guard (pieces [] body).isSome
    return .object body
  | "(" :: ts =>
    let (formals, suffix) := ts.span (· != ")")
    let ")" :: body := suffix | none
    let (formals, body) ← named (compact formals) body
    let params ← parameters formals
    let body := trimmed body
    guard (pieces params body).isSome
    return .function params body
  | _ => none

/-- Direct, nonempty quoted or angle names, including simple subdirectories.
    Preserve delimiters as part of the key, and reject internal whitespace. -/
def header (ts : Tokens) : Option String := do
  let name := String.join (trimmed ts)
  let first :: rest := name.toList | none
  let last :: path := rest.reverse | none
  guard ((first == '"' && last == '"') || (first == '<' && last == '>'))
  guard (!path.isEmpty && path.all (fun c => idChar c || c == '.' || c == '-' || c == '/'))
  guard (!name.contains "//")
  return name

/-- A defined-test with optional logical negation. -/
abbrev NameTest := Bool × String

def nameTest (ts : Tokens) : Option NameTest := do
  let (neg, body) := match ts with
    | "!" :: rest => (true, rest)
    | _ => (false, ts)
  match body with
  | ["defined", name] | ["defined", "(", name, ")"] =>
    guard (macroName name)
    return (neg, name)
  | _ => none

inductive Test where
  | defined (name : String)
  | allDefined (terms : List NameTest)
  | anyDefined (terms : List NameTest)
  | expression (ts : Tokens)
  deriving Repr, DecidableEq

/-- Logical negation of a scalar or an individual defined-test. -/
abbrev Condition := Bool × Test

/-- Preserve direct defined-tests, including homogeneous chains. Other
    expressions are evaluated only when the branch needs a decision. -/
def condition (ts : Tokens) : Option Condition := do
  guard (!ts.isEmpty)
  if ts.contains "&&" then
    if let some tests := (ts.splitOn "&&").mapM nameTest then
      return (false, .allDefined tests)
  if ts.contains "||" then
    if let some tests := (ts.splitOn "||").mapM nameTest then
      return (false, .anyDefined tests)
  if let some (neg, name) := nameTest ts then return (neg, .defined name)
  return (false, .expression ts)

inductive Directive where
  /-- Lines without a directive between them. -/
  | text (lines : List Marked)
  | null
  | define (name : String) (value : Macro)
  | undef (name : String)
  | includeFile (name : String)
  | start (test : Condition)
  | elif (test : Condition)
  | otherwise
  | finish
  /-- `#line`, with the line where it ends: the next line has this number,
      and the file this name if there is one. -/
  | line (last number : Nat) (file : Option String)
  /-- `#error`, and a directive without a meaning here. It has to be skipped. -/
  | error
  deriving Repr, DecidableEq

/-- The directives that a skipped group ignores. -/
def simple (keyword : String) (args : Tokens) : Option Directive := do
  match keyword, compact args with
  | "define", _ =>
    let name :: afterName := trimLeft args | none
    guard (macroName name)
    return .define name (← definition afterName)
  | "undef", [name] => guard (macroName name); return .undef name
  | "include", _ => return .includeFile (← header args)
  | _, _ => none

def control (keyword : String) (args : Tokens) : Option Directive := do
  if ["ifdef", "ifndef", "if", "elif", "else", "endif"].contains keyword then
    match keyword, compact args with
    | "ifdef", [name] => guard (macroName name); return .start (false, .defined name)
    | "ifndef", [name] => guard (macroName name); return .start (true, .defined name)
    | "if", ts => return .start (← condition ts)
    | "elif", ts => return .elif (← condition ts)
    | "else", [] => return .otherwise
    | "endif", [] => return .finish
    | _, _ => none
  else return (simple keyword args).getD .error

/-- A string literal without a prefix and without a backslash. -/
def plainString (t : String) : Option String :=
  match t.toList with
  | '"' :: cs =>
    if cs.getLast? == some '"' && !cs.contains '\\' then some (String.ofList cs.dropLast) else none
  | _ => none

/-- The operands of `#line`, a decimal number and perhaps a name. A directive
    in the third form, whose operands come from macros, is refused. -/
def relabel (last : Option Place) (args : Tokens) : Option Directive := do
  let last ← last
  let digits :: name := compact args | none
  guard (digits.toList.all Char.isDigit)
  let n ← digits.toNat?
  guard (0 < n && n ≤ 2147483647)
  match name with
  | [] => return .line last.line n none
  | [name] => return .line last.line n (some (← plainString name))
  | _ => none

/-- A line and the end of the line. -/
abbrev Line := Marked × String × Marks

def line (l : Line) : Option Directive :=
  match trimLeft (spell l.1) with
  | "#" :: rest | "%:" :: rest =>
    match trimLeft rest with
    | [] => some .null
    | "line" :: args => some ((relabel l.2.2.place args).getD .error)
    | key :: args => control key args
  | _ => some (.text [Marked.trimmed l.1])

/-- Lines of text that follow each other are one text, since a macro call
    can go on in the next line. A directive ends the text. -/
def merge : List Directive → List Directive
  | [] => []
  | d :: ds => match d, merge ds with
    | .text a, .text b :: ds => .text (a ++ b) :: ds
    | d, ds => d :: ds

/-- The tokens of a source with their places in the file with this name. -/
def placed (file : Option String) (ts : List (String × Nat)) : Marked :=
  ts.map fun t => (t.1, ⟨[], [], some ⟨file, t.2⟩⟩)

/-- The lines of a source after phase 3. Nothing ends the last one. -/
def split (ts : Marked) : List Line :=
  (ts.splitOnP (·.1 == "\n")).zip (ts.filter (·.1 == "\n") ++ [("", .none)])

def lines (ts : Marked) : Option (List Directive) := ((split ts).mapM line).map merge

/-- The tokens of some lines. The end of a line is white space. -/
def joined : List Marked → Marked
  | [] => []
  | l :: ls => l ++ (" ", .none) :: joined ls

/-- The number of open parentheses after a line. -/
def nesting (depth : Nat) (ts : Marked) : Nat :=
  ts.foldl (fun n t => if t.1 == "(" then n + 1 else if t.1 == ")" then n - 1 else n) depth

/-- Cut the lines where no parenthesis is open and the next line does not
    open one. Most calls are inside of such a part. -/
def parts (depth : Nat) : List Marked → List Marked
  | [] => []
  | l :: ls =>
    let depth := nesting depth l
    match parts depth ls with
    | [] => [l ++ [(" ", .none)]]
    | p :: ps =>
      if depth != 0 || (ls.find? (!·.isEmpty)).any (·.head?.any (·.1 == "(")) then
        (l ++ (" ", .none) :: p) :: ps
      else (l ++ [(" ", .none)]) :: p :: ps

/-- Do the parts begin with a parenthesis? -/
def opens : List Marked → Bool
  | [] => false
  | p :: ps => match Marked.trimLeft p with
    | [] => opens ps
    | t :: _ => t.1 == "("

/-- Expand each part on its own, if no call goes over its end. -/
def expandParts (fuel : Nat) (defs : Macros) : List Marked → Option Marked
  | [] => some []
  | p :: ps =>
    if opens ps then none
    else (rescan defs fuel p).bind fun v => (expandParts fuel defs ps).map (v ++ ·)

/-- Does the text end in the name of a function-like macro? The call could go
    on after the directive that ends the text. -/
def pending (defs : Macros) (out : Marked) : Bool :=
  match Marked.trimLeft out.reverse with
  | [] => false
  | (t, off) :: _ => !off.sure.contains t && match defs.lookup t with
    | some (.function ..) => true
    | _ => false

/-- Expand the lines of a text in parts, and all at once if this fails. -/
def expandLines (fuel : Nat) (defs : Macros) (ls : List Marked) : Option Tokens :=
  ((expandParts fuel defs (parts 0 ls)).or (rescan defs fuel (joined ls))).bind fun v =>
    if pending defs v then none else some (spell v)

def definedValue (defs : Macros) (name : String) : String :=
  if (defs.lookup name).isSome then "1" else "0"

/-- Resolve raw defined operands before ordinary macro expansion so the
    operand's own replacement cannot change the lookup key. -/
def resolveDefined (defs : Macros) : Tokens → Option Tokens
  | [] => some []
  | t :: rest =>
    if t != "defined" then (resolveDefined defs rest).map (t :: ·)
    else match rest with
      | "(" :: name :: ")" :: ts =>
        if macroName name then (resolveDefined defs ts).map (definedValue defs name :: ·)
        else none
      | name :: ts =>
        if macroName name then (resolveDefined defs ts).map (definedValue defs name :: ·)
        else none
      | [] => none

def holds (defs : Macros) (test : NameTest) : Bool :=
  test.1 != (defs.lookup test.2).isSome

def evalTest (fuel : Nat) (defs : Macros) : Test → Option Bool
  | .defined name => some (defs.lookup name).isSome
  | .allDefined terms => some (terms.all (holds defs))
  | .anyDefined terms => some (terms.any (holds defs))
  | .expression ts => do
    let resolved ← resolveDefined defs ts
    let out ← expand defs [] fuel resolved
    let n ← Expression.eval fuel (compact out)
    return n.value != 0

def evaluate (fuel : Nat) (defs : Macros) (test : Condition) : Option Bool :=
  (evalTest fuel defs test.2).map (fun b => test.1 != b)

structure Arm where
  selected : Bool
  taken : Bool
  sawElse : Bool
  deriving Repr, DecidableEq

/-- What the last `#line` of a file says about the lines after `last`. -/
structure Origin where
  last : Nat
  number : Nat
  file : Option String
  deriving Repr, DecidableEq

/-- The place that a token has after `#line`. -/
def Origin.place (o : Origin) (p : Place) : Place :=
  ⟨o.file.or p.file, o.number + (p.line - (o.last + 1))⟩

/-- Lines of text with the places that `#line` gives them. -/
def shifted : Option Origin → List Marked → List Marked
  | none, ls => ls
  | some o, ls => ls.map fun l => l.map fun t => (t.1, { t.2 with place := t.2.place.map o.place })

structure State where
  defs : Macros := []
  stack : List Arm := []
  /-- For the file that is read. -/
  origin : Option Origin := none
  deriving Repr, DecidableEq

def active (stack : List Arm) : Bool := stack.all (·.selected)

inductive Action where
  | emit (ts : Tokens)
  | includeFile (name : String)
  deriving Repr, DecidableEq

/-- Even a nested conditional in a skipped group pushes a frame, without
    evaluating its expression. The same applies after a branch was taken. -/
def choose (fuel : Nat) (defs : Macros) (enabled : Bool) (test : Condition) : Option Bool :=
  if enabled then evaluate fuel defs test else some false

def step (fuel : Nat) (s : State) (d : Directive) : Option (State × Action) := do
  match d with
  | .start test =>
    let b ← choose fuel s.defs (active s.stack) test
    return ({s with stack := ⟨b, b, false⟩ :: s.stack}, .emit [])
  | .elif test =>
    let ⟨_, taken, false⟩ :: stack := s.stack | none
    let b ← choose fuel s.defs (active stack && !taken) test
    return ({s with stack := ⟨b, taken || b, false⟩ :: stack}, .emit [])
  | .otherwise =>
    let ⟨_, taken, false⟩ :: stack := s.stack | none
    return ({s with stack := ⟨!taken, true, true⟩ :: stack}, .emit [])
  | .finish =>
    let _ :: stack := s.stack | none
    return ({s with stack}, .emit [])
  | _ =>
    if !active s.stack then return (s, .emit [])
    match d with
    | .text ls => return (s, .emit (compact (← expandLines fuel s.defs (shifted s.origin ls))))
    | .null => return (s, .emit [])
    | .define name value =>
      match s.defs.lookup name with
      | none => return ({s with defs := (name, value) :: s.defs}, .emit [])
      | some old => guard (old.same value); return (s, .emit [])
    | .undef name =>
      return ({s with defs := s.defs.filter (·.1 != name)}, .emit [])
    | .includeFile name => return (s, .includeFile name)
    | .line last n file =>
      return ({s with origin := some ⟨last, n, file.or (s.origin.bind (·.file))⟩}, .emit [])
    | _ => none

end LCC.Cparser.Preprocess
