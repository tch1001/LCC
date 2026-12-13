/-
  Restricted C conditional expressions. Values and all intermediate results
  stay in the nonnegative range shared by intmax_t and uintmax_t on the
  supported ABI. Reject overflow, negative results, shifts, division by
  zero, short-circuit cases with uncheckable operands and unsupported forms.
-/
import LCC.Cparser.Preprocess.Macros

namespace LCC.Cparser.Preprocess

def macroName (name : String) : Bool :=
  identifier name && ordinaryToken name && name != "defined"

namespace Expression

def bounded (n : Nat) : Option Nat :=
  if n < 2^63 then some n else none

def digit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def digits (base : Nat) (cs : Chars) : Option Nat := do
  guard (!cs.isEmpty)
  cs.foldlM (fun n c => do
    let d ← digit c
    guard (d < base)
    bounded (base * n + d)) 0

/-- Decimal, octal and hexadecimal, with an optional unsigned suffix.
    A remaining identifier after preprocessing denotes zero. -/
def number (s : String) : Option Nat :=
  if macroName s then some 0
  else
    let chars := match s.toList.reverse with
      | 'u' :: rest | 'U' :: rest => rest.reverse
      | _ => s.toList
    match chars with
    | '0' :: 'x' :: cs | '0' :: 'X' :: cs => digits 16 cs
    | '0' :: _ => digits 8 chars
    | _ => digits 10 chars

def rank : String → Option Nat
  | "||" => some 1
  | "&&" => some 2
  | "|" => some 3
  | "^" => some 4
  | "&" => some 5
  | "==" | "!=" => some 6
  | "<" | ">" | "<=" | ">=" => some 7
  | "+" | "-" => some 8
  | "*" | "/" | "%" => some 9
  | _ => none

def applyOp (op : String) (x y : Nat) : Option Nat :=
  match op with
  | "||" => some (if x != 0 || y != 0 then 1 else 0)
  | "&&" => some (if x != 0 && y != 0 then 1 else 0)
  | "|" => bounded (x ||| y)
  | "^" => bounded (x ^^^ y)
  | "&" => bounded (x &&& y)
  | "==" => some (if x == y then 1 else 0)
  | "!=" => some (if x != y then 1 else 0)
  | "<" => some (if x < y then 1 else 0)
  | ">" => some (if x > y then 1 else 0)
  | "<=" => some (if x ≤ y then 1 else 0)
  | ">=" => some (if x ≥ y then 1 else 0)
  | "+" => bounded (x + y)
  | "-" => if y ≤ x then bounded (x - y) else none
  | "*" => bounded (x * y)
  | "/" => if y != 0 then bounded (x / y) else none
  | "%" => if y != 0 then bounded (x % y) else none
  | _ => none

inductive View where
  | scalar (s : String)
  | group (body : Tokens)
  | negate (body : Tokens)
  | binary (op : String) (left right : Tokens)
  deriving Repr

/-- Record the rightmost operator at the lowest top-level precedence.
    Equal precedence therefore groups to the left. Fail on unbalanced
    parentheses. Prefix + and - are intentionally not supported. -/
def select (depth : Nat) (left : Tokens) (best : Option (Nat × View)) :
    Tokens → Option (Option (Nat × View))
  | [] => if depth == 0 then some best else none
  | t :: ts =>
    if t == "(" then select (depth + 1) (t :: left) best ts
    else if t == ")" then
      if depth == 0 then none else select (depth - 1) (t :: left) best ts
    else
      let next := match rank t with
        | some r =>
          if depth == 0 && best.all (fun p => r ≤ p.1) then
            some (r, .binary t left.reverse ts)
          else best
        | none => best
      select depth (t :: left) next ts

def view (ts : Tokens) : Option View := do
  match ← select 0 [] none ts with
  | some (_, op) => return op
  | none =>
    match ts with
    | [s] => return .scalar s
    | "!" :: body => return .negate body
    | "(" :: body =>
      let ")" :: rev := body.reverse | none
      return .group rev.reverse
    | _ => none

def eval : Nat → Tokens → Option Nat
  | 0, _ => none
  | fuel + 1, ts => do
    match ← view ts with
    | .scalar s => number s
    | .group body => eval fuel body
    | .negate body => return if (← eval fuel body) == 0 then 1 else 0
    | .binary op left right =>
      let x ← eval fuel left
      let y ← eval fuel right
      applyOp op x y

end Expression
end LCC.Cparser.Preprocess
