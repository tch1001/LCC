/-
  Phase 4 macro expansion. Ordinary substitution uses expanded arguments,
  then rescans the replacement. This subset rejects recursion and calls
  straddling a line or a replacement boundary. No token pasting, stringizing,
  or variadic macros. Definitions are checked separately by the directive
  interpreter.
-/
import LCC.Cparser.Preprocess.Tokens

namespace LCC.Cparser.Preprocess

inductive Macro where
  | object (body : Tokens)
  | function (params body : Tokens)
  deriving Repr, DecidableEq

abbrev Macros := List (String × Macro)
abbrev Args := List Tokens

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

def actuals (params : Tokens) (raw : Args) : Args :=
  if params.isEmpty && raw == [[]] then [] else raw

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
        let "(" :: rest := ts | none
        let (raw, tail) ← arguments 0 [] [] rest
        let args := actuals params raw
        guard (args.length == params.length)
        let values ← expandArgs defs disabled fuel args
        let replacement ← expand defs (t :: disabled) fuel (substitute params values body)
        return replacement ++ (← expand defs disabled fuel tail)

  def expandArgs (defs : Macros) (disabled : Tokens) : Nat → Args → Option Args
    | _, [] => some []
    | 0, _ :: _ => none
    | fuel + 1, arg :: args => do
      let value ← expand defs disabled fuel arg
      return value :: (← expandArgs defs disabled fuel args)
end

end LCC.Cparser.Preprocess
