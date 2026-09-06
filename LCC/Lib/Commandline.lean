/-
  LCC — Lean C Compiler
  Port of `lib/Commandline.ml` (OCaml, unverified in CompCert too).

  The OCaml parser mutates arbitrary refs through closures.  This port keeps
  the same action algebra but threads an arbitrary caller state explicitly,
  so driver flags can be parsed without global mutable references.
-/
import Std.Data.String.ToInt
import LCC.Lib.Responsefile

namespace LCC.Commandline

/-! ## Patterns and the small regexp subset used by CompCert's driver -/

inductive pattern : Type where
  | Exact (text : String)
  | Prefix (text : String)
  | Suffix (text : String)
  | Regexp (text : String)
deriving Repr, DecidableEq, Inhabited

/-- Source-compatible constructor for a regular-expression pattern. -/
def _Regexp (text : String) : pattern := .Regexp text

inductive regex_atom : Type where
  | any
  | literal (c : Char)
  | oneOf (chars : List Char)

inductive regex_quantifier : Type where
  | once
  | star
  | plus
  | optional

inductive regex_node : Type where
  | atom (value : regex_atom)
  | sequence (nodes : List regex_node)
  | alternative (nodes : List regex_node)
  | repeat (node : regex_node) (quantifier : regex_quantifier)

private def parseClass : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | ']' :: rest, acc => some (acc.reverse, rest)
  | '\\' :: c :: rest, acc => parseClass rest (c :: acc)
  | c :: rest, acc => parseClass rest (c :: acc)

private def quantifier : List Char → regex_quantifier × List Char
  | '*' :: rest => (.star, rest)
  | '+' :: rest => (.plus, rest)
  | '?' :: rest => (.optional, rest)
  | rest => (.once, rest)

private def sequenceNode (nodes : List regex_node) : regex_node :=
  match nodes.reverse with
  | [] => .sequence []
  | [node] => node
  | nodes => .sequence nodes

private def alternativeNode (left right : regex_node) : regex_node :=
  match left, right with
  | .alternative leftNodes, .alternative rightNodes =>
      .alternative (leftNodes ++ rightNodes)
  | .alternative leftNodes, _ => .alternative (leftNodes ++ [right])
  | _, .alternative rightNodes => .alternative (left :: rightNodes)
  | _, _ => .alternative [left, right]

/- The OCaml [Str] syntax used by CompCert includes escaped groups and
   alternation, e.g. [\(ccomp\|msvc\|vi\)].  This parser deliberately
   implements that syntax plus the atom/class/quantifier subset used by the
   command-line specifications. -/
private partial def parseRegex (chars : List Char) (stopAtGroupEnd : Bool) :
    Option (regex_node × List Char) :=
  let rec loop (remaining : List Char) (acc : List regex_node) :
      Option (regex_node × List Char) :=
    match remaining with
    | [] =>
        if stopAtGroupEnd then none
        else some (sequenceNode acc, [])
    | '\\' :: ')' :: rest =>
        if stopAtGroupEnd then some (sequenceNode acc, rest) else none
    | '\\' :: '|' :: rest =>
        match parseRegex rest stopAtGroupEnd with
        | none => none
        | some (right, tail) =>
            let left := sequenceNode acc
            some (alternativeNode left right, tail)
    | '\\' :: '(' :: rest =>
        match parseRegex rest true with
        | none => none
        | some (group, tail) =>
            let (q, afterQuantifier) := quantifier tail
            loop afterQuantifier (regex_node.repeat group q :: acc)
    | '\\' :: c :: rest =>
        let (q, afterQuantifier) := quantifier rest
        loop afterQuantifier (.repeat (.atom (.literal c)) q :: acc)
    | '\\' :: [] => none
    | '.' :: rest =>
        let (q, afterQuantifier) := quantifier rest
        loop afterQuantifier (.repeat (.atom .any) q :: acc)
    | '[' :: rest =>
        match parseClass rest [] with
        | none => none
        | some (chars, tail) =>
            let (q, afterQuantifier) := quantifier tail
            loop afterQuantifier (.repeat (.atom (.oneOf chars)) q :: acc)
    | '|' :: rest =>
        match parseRegex rest stopAtGroupEnd with
        | none => none
        | some (right, tail) =>
            let left := sequenceNode acc
            some (alternativeNode left right, tail)
    | c :: rest =>
        let (q, afterQuantifier) := quantifier rest
        loop afterQuantifier (.repeat (.atom (.literal c)) q :: acc)
  loop chars []

private def stripLeadingAnchor : List Char → List Char
  | '^' :: rest => rest
  | chars => chars

private def stripTrailingAnchor : List Char → Bool × List Char
  | [] => (false, [])
  | chars =>
      match chars.reverse with
      | '$' :: revBody => (true, revBody.reverse)
      | _ => (false, chars)

private def compileRegex (text : String) : Option (Bool × regex_node) :=
  let chars := text.toList
  let chars := stripLeadingAnchor chars
  let (full, body) := stripTrailingAnchor chars
  match parseRegex body false with
  | some (node, []) => some (full, node)
  | _ => none

private def atomMatches : regex_atom → Char → Bool
  | .any, _ => true
  | .literal wanted, actual => wanted == actual
  | .oneOf chars, actual => chars.any (· == actual)

/- The backtracking is over tokens and input characters, so it is finite for
   the one-character atoms produced above.  `partial` keeps the translation
   close to the regexp engine used by OCaml's `Str` module. -/
mutual
  private partial def matchNode : regex_node → List Char → List (List Char)
    | .atom atom, input =>
        match input with
        | c :: tail => if atomMatches atom c then [tail] else []
        | [] => []
    | .sequence nodes, input =>
        nodes.foldl (fun inputs node => inputs.flatMap (matchNode node)) [input]
    | .alternative nodes, input =>
        nodes.flatMap (fun node => matchNode node input)
    | .repeat node quantifier, input =>
        match quantifier with
        | .once => matchNode node input
        | .optional => input :: matchNode node input
        | .star => matchStar input.length.succ node input
        | .plus =>
            (matchNode node input).flatMap (fun rest =>
              matchStar input.length node rest)

  private partial def matchStar : Nat → regex_node → List Char → List (List Char)
    | 0, _, input => [input]
    | fuel + 1, node, input =>
        let progressed := (matchNode node input).filter (fun rest =>
          rest.length < input.length)
        input :: progressed.flatMap (fun rest => matchStar fuel node rest)
end

private def regexpMatches (regexp text : String) : Bool :=
  match compileRegex regexp with
  | none => false
  | some (full, node) =>
      if full then (matchNode node text.toList).any List.isEmpty
      else !(matchNode node text.toList).isEmpty

def match_pattern (text : String) : pattern → Bool
  | .Exact expected => text == expected
  | .Prefix pfx => pfx.length < text.length && text.startsWith pfx
  | .Suffix sfx => sfx.length < text.length && text.endsWith sfx
  | .Regexp regexp => regexpMatches regexp text

inductive CmdError : Type where
  | unknown (argument : String)
  | expectsArgument (option : String)
  | integerArgument (option argument : String)
  | invalid (message : String)
deriving Repr, DecidableEq, Inhabited

def CmdError.message : CmdError → String
  | .unknown argument => s!"unknown argument `{argument}`"
  | .expectsArgument option => s!"option `{option}` expects an argument"
  | .integerArgument option _ =>
      s!"argument to option `{option}` must be an integer"
  | .invalid message => message

/-! ## Actions -/

inductive action (σ : Type) : Type where
  | Set (setTrue : σ → σ)
  | Unset (setFalse : σ → σ)
  | Self (f : String → σ → σ)
  | String (f : String → σ → σ)
  | Integer (f : Int → σ → σ)
  | SelfResult (f : String → σ → Except CmdError σ)
  | Ignore
  | Unit (f : σ → σ)

def find_action {σ : Type} (text : String) (spec : List (pattern × action σ)) :
    Option (action σ) :=
  let exact := spec.find? (fun (p, _) =>
    match p with
    | .Exact expected => text == expected
    | _ => false)
  match exact with
  | some (_, a) => some a
  | none => spec.find? (fun (p, _) =>
      match p with
      | .Exact _ => false
      | .Prefix pfx => match_pattern text (.Prefix pfx)
      | .Suffix sfx => match_pattern text (.Suffix sfx)
      | .Regexp regexp => match_pattern text (.Regexp regexp)) |>.map (·.2)

private def parseList {σ : Type} (spec : List (pattern × action σ)) :
    List String → σ → Except CmdError σ
  | [], state => .ok state
  | argument :: rest, state =>
      match find_action argument spec with
      | none => .error (.unknown argument)
      | some (.Set f) => parseList spec rest (f state)
      | some (.Unset f) => parseList spec rest (f state)
      | some (.Self f) => parseList spec rest (f argument state)
      | some (.SelfResult f) =>
          match f argument state with
          | .ok state' => parseList spec rest state'
          | .error error => .error error
      | some (.String f) =>
          match rest with
          | value :: rest' => parseList spec rest' (f value state)
          | [] => .error (.expectsArgument argument)
      | some (.Integer f) =>
          match rest with
          | value :: rest' =>
              match value.toInt? with
              | some n => parseList spec rest' (f n state)
              | none => .error (.integerArgument argument value)
          | [] => .error (.expectsArgument argument)
      | some .Ignore =>
          match rest with
          | _ :: rest' => parseList spec rest' state
          | [] => .error (.expectsArgument argument)
      | some (.Unit f) => parseList spec rest (f state)

/-- Parse an explicit argument range, preserving CompCert's inclusive bounds. -/
def parse_array {σ : Type} (spec : List (pattern × action σ)) (argv : List String)
    (first last : Nat) (state : σ) : Except CmdError σ :=
  let arguments := if first ≤ last then (argv.drop first).take (last - first + 1) else []
  parseList spec arguments state

/-- Parse all supplied arguments.  Use `parse_array` with `first = 1` for an
    argv list that includes the executable name, as in OCaml `Sys.argv`. -/
def parse_args {σ : Type} (spec : List (pattern × action σ)) (args : List String)
    (state : σ) : Except CmdError σ :=
  parseList spec args state

/-- Source-shaped command-line entry point over an argv list. -/
def parse_cmdline {σ : Type} (spec : List (pattern × action σ)) (argv : List String)
    (state : σ) : Except CmdError σ :=
  if argv.isEmpty then .ok state
  else parse_array spec argv 1 (argv.length - 1) state

/-- IO-shaped command-line entry point corresponding to CompCert's global
    expanded `argv`: response files are expanded before parsing. -/
def parse_cmdline_expanded {σ : Type} (spec : List (pattern × action σ))
    (argv : Array String) (state : σ) : IO (Except CmdError σ) := do
  let expanded ← Responsefile.expandargv argv
  pure (parse_cmdline spec expanded.toList state)

def longopt {σ : Type} (key : String) (f : String → σ → σ) : pattern × action σ :=
  (.Prefix (key ++ "="), .Self fun text state => f (text.drop (key.length + 1)).toString state)

def longopt_int {σ : Type} (key : String) (f : Int → σ → σ) :
    pattern × action σ :=
  (.Prefix (key ++ "="), .SelfResult fun text state =>
    let value := (text.drop (key.length + 1)).toString
    match value.toInt? with
    | some n => .ok (f n state)
    | none => .error (.integerArgument key value))

end LCC.Commandline
