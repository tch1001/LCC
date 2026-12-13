/-
  Phase 4 line grammar and local directive execution. The include action
  is discharged by the file interpreter. Header names are keys in an
  explicit environment, never filesystem requests.
-/
import LCC.Cparser.Preprocess.Macros

namespace LCC.Cparser.Preprocess

def compact (ts : Tokens) : Tokens := ts.filter (· != " ")
def trimLeft (ts : Tokens) : Tokens := ts.dropWhile (· == " ")
def trimmed (ts : Tokens) : Tokens := (trimLeft (trimLeft ts).reverse).reverse

def macroName (name : String) : Bool :=
  identifier name && ordinaryToken name && name != "defined"

def parameters (ts : Tokens) : Option Tokens := do
  if ts.isEmpty then return []
  let params ← (ts.splitOn ",").mapM fun
    | ["..."] => some "__VA_ARGS__"
    | [name] => if macroName name then some name else none
    | _ => none
  guard (params.eraseDups == params)
  guard (!params.dropLast.contains "__VA_ARGS__")
  return params

/-- Whitespace immediately after the macro name distinguishes an object
    replacement starting with '(' from a function parameter list. -/
def definition (afterName : Tokens) : Option Macro := do
  match afterName with
  | [] => return .object []
  | " " :: ts =>
    let body := compact ts
    guard (body.all ordinaryToken)
    return .object body
  | "(" :: ts =>
    let (formals, suffix) := (compact ts).span (· != ")")
    let ")" :: body := suffix | none
    let params ← parameters formals
    let variadic := params.getLast? == some "__VA_ARGS__"
    guard (body.all (fun t => ordinaryToken t || (variadic && t == "__VA_ARGS__")))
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

/-- Allow conjunctions or disjunctions of defined-tests. Mixed operators
    and general expressions are outside this grammar. -/
def condition (ts : Tokens) : Option Condition := do
  if ts.contains "&&" then
    return (false, .allDefined (← (ts.splitOn "&&").mapM nameTest))
  if ts.contains "||" then
    return (false, .anyDefined (← (ts.splitOn "||").mapM nameTest))
  if let some (neg, name) := nameTest ts then return (neg, .defined name)
  let (neg, body) := match ts with
    | "!" :: rest => (true, rest)
    | _ => (false, ts)
  guard (!body.isEmpty && !body.contains "defined")
  return (neg, .expression body)

inductive Directive where
  | text (ts : Tokens)
  | define (name : String) (value : Macro)
  | undef (name : String)
  | includeFile (name : String)
  | start (test : Condition)
  | elif (test : Condition)
  | otherwise
  | finish
  | error
  deriving Repr, DecidableEq

def control (keyword : String) (args : Tokens) : Option Directive := do
  match keyword, compact args with
  | "define", _ =>
    let name :: afterName := trimLeft args | none
    guard (macroName name)
    return .define name (← definition afterName)
  | "undef", [name] => guard (macroName name); return .undef name
  | "include", _ => return .includeFile (← header args)
  | "ifdef", [name] => guard (macroName name); return .start (false, .defined name)
  | "ifndef", [name] => guard (macroName name); return .start (true, .defined name)
  | "if", ts => return .start (← condition ts)
  | "elif", ts => return .elif (← condition ts)
  | "else", [] => return .otherwise
  | "endif", [] => return .finish
  | "error", _ => return .error
  | _, _ => none

def line (ts : Tokens) : Option Directive :=
  match trimLeft ts with
  | "#" :: rest | "%:" :: rest =>
    match trimLeft rest with
    | [] => some (.text [])
    | key :: args => control key args
  | _ => some (.text (compact ts))

def lines (ts : Tokens) : Option (List Directive) :=
  (ts.splitOn "\n").mapM line

/-- After macro expansion, a remaining identifier denotes zero. The
    restricted integer grammar has no suffixes, operators or leading zeros. -/
def truth : Tokens → Option Bool
  | [t] => if t == "0" || macroName t then some false
      else if !t.isEmpty && !t.startsWith "0" && t.toList.all Char.isDigit then some true
      else none
  | _ => none

def holds (defs : Macros) (test : NameTest) : Bool :=
  test.1 != (defs.lookup test.2).isSome

def evalTest (fuel : Nat) (defs : Macros) : Test → Option Bool
  | .defined name => some (defs.lookup name).isSome
  | .allDefined terms => some (terms.all (holds defs))
  | .anyDefined terms => some (terms.any (holds defs))
  | .expression ts => (expand defs [] fuel ts).bind truth

def evaluate (fuel : Nat) (defs : Macros) (test : Condition) : Option Bool :=
  (evalTest fuel defs test.2).map (fun b => test.1 != b)

structure Arm where
  selected : Bool
  taken : Bool
  sawElse : Bool
  deriving Repr, DecidableEq

structure State where
  defs : Macros := []
  stack : List Arm := []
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
    | .text ts => return (s, .emit (← expand s.defs [] fuel ts))
    | .define name value =>
      guard (s.defs.lookup name).isNone
      return ({s with defs := (name, value) :: s.defs}, .emit [])
    | .undef name =>
      return ({s with defs := s.defs.filter (·.1 != name)}, .emit [])
    | .includeFile name => return (s, .includeFile name)
    | _ => none

end LCC.Cparser.Preprocess
