/-
  Checked, freestanding preprocessing path. No host preprocessor, filesystem
  lookup or implicit compiler builtins. The frontend adapter is separate.
-/
import LCC.Cparser.Preprocess.Directives

namespace LCC.Cparser.Preprocess

abbrev Headers := List (String × String)

structure Env where
  /-- Include keys retain quote/angle delimiters. The first match wins. -/
  headers : Headers := []
  /-- Explicit initial decimal object macros. No implicit host definitions. -/
  predefined : List (String × Nat) := [("__STDC__", 1), ("__STDC_VERSION__", 201112),
    ("__STDC_HOSTED__", 0)]
  /-- Single-identifier object macros, such as an ABI type spelling. -/
  aliases : List (String × String) := []
  /-- Initial definitions of any form, such as those of a host compiler. -/
  macros : Macros := []
  /-- The name of the source for `__FILE__`. -/
  file : Option String := none
  /-- The names of the headers for `__FILE__`, by include key. -/
  paths : List (String × String) := []
  /-- Maximum height, not a bound on total work. -/
  fuel : Nat := 4096
  deriving Repr

def initialDefs (env : Env) : Macros :=
  (env.predefined.map fun (k, n) => (k, .object [toString n])) ++
  (env.aliases.map fun (k, v) => (k, .object [v])) ++ env.macros

def readSource (file : Option String) (source : String) : Option (List Directive) :=
  (numbered source).bind fun ts => lines (placed file ts)

/-- The macros that a text of nothing but `#define` lines defines, such as
    the output of `gcc -dM -E`. -/
def definitions (text : String) : Option Macros := do
  let ds ← readSource none text
  let defs ← (ds.filter fun | .text ts => !ts.all (·.isEmpty) | _ => true).mapM fun
    | .define name value => some (name, value)
    | _ => none
  guard ((defs.map (·.1)).Nodup)
  return defs

/-- The conditional stack belongs to one file, while the definition
    table passes into and back out of every included source. -/
def process (headers paths : Headers) (budget : Nat) :
    Nat → State → List Directive → Option (Macros × Tokens)
  | _, s, [] =>
    if s.stack.isEmpty then some (s.defs, []) else none
  | 0, _, _ :: _ => none
  | fuel + 1, s, d :: ds => do
    let (s', act) ← step budget s d
    match act with
    | .emit ts =>
      let (final, rest) ← process headers paths budget fuel s' ds
      return (final, ts ++ rest)
    | .includeFile name =>
      let source ← headers.lookup name
      let included ← readSource (paths.lookup name) source
      let (defs, ts) ← process headers paths budget fuel ⟨s'.defs, [], none⟩ included
      let (final, rest) ← process headers paths budget fuel ⟨defs, s'.stack, s'.origin⟩ ds
      return (final, ts ++ rest)

def preprocess (env : Env) (source : String) : Option Tokens := do
  guard (env.predefined.all (fun (name, _) => macroName name) &&
    env.aliases.all (fun (name, value) => macroName name && macroName value))
  let ds ← readSource env.file source
  let (_, out) ← process env.headers env.paths env.fuel env.fuel ⟨initialDefs env, [], none⟩ ds
  return out

/-- Always separate adjacent token spellings and terminate the file. -/
def render (ts : Tokens) : String := String.intercalate " " ts ++ "\n"

def spellings (ts : Tokens) : Tokens := ts.filter (fun t => t != " " && t != "\n")

/-- Require a successful round trip through the preprocessing-token grammar.
    This also rejects a newly formed trigraph inside a spliced literal. -/
def run (env : Env) (source : String) : Option String := do
  let ts ← preprocess env source
  let text := render ts
  let out ← tokens text
  guard (spellings out == ts)
  return text

end LCC.Cparser.Preprocess
