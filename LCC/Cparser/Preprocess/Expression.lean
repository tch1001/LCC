/-
  C conditional expressions over intmax_t and uintmax_t, both of 64 bits as on
  all supported ABIs. Reject signed overflow, division by zero, shifts without
  a meaning, and operands without a value even where C does not evaluate them.
-/
import LCC.Cparser.Preprocess.Macros

namespace LCC.Cparser.Preprocess

def macroName (name : String) : Bool :=
  identifier name && ordinaryToken name && name != "defined"

namespace Expression

/-- A value of intmax_t or, if `unsigned`, of uintmax_t. -/
structure Value where
  unsigned : Bool := false
  value : Int
  deriving Repr, DecidableEq

def Value.InRange (v : Value) : Prop :=
  if v.unsigned then 0 ≤ v.value ∧ v.value < 2^64 else -2^63 ≤ v.value ∧ v.value < 2^63

instance : DecidablePred Value.InRange := fun v => by unfold Value.InRange; infer_instance

def Value.exact (unsigned : Bool) (n : Int) : Option Value :=
  if Value.InRange ⟨unsigned, n⟩ then some ⟨unsigned, n⟩ else none

/-- Unsigned results wrap around, signed ones must fit. -/
def Value.make (unsigned : Bool) (n : Int) : Option Value :=
  Value.exact unsigned (if unsigned then n % 2^64 else n)

def Value.truth (b : Bool) : Value := ⟨false, if b then 1 else 0⟩

/-- The value after the conversion to uintmax_t, if one operand is unsigned. -/
def Value.converted (unsigned : Bool) (v : Value) : Int :=
  if unsigned then v.value % 2^64 else v.value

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
    return base * n + d) 0

/-- The suffixes of integer constants, the longest first. -/
def suffixes : List Chars :=
  let u := [['u'], ['U']]
  let l := [['l', 'l'], ['L', 'L'], ['l'], ['L']]
  let both := fun l => u.flatMap fun u => [u ++ l, l ++ u]
  (l.take 2).flatMap both ++ (l.drop 2).flatMap both ++ l ++ u

/-- A constant without its suffix, and whether the suffix has a `u`. -/
def unsuffixed (cs : Chars) : Bool × Chars :=
  match suffixes.find? (·.isSuffixOf cs) with
  | some s => (s.any (·.toLower == 'u'), cs.take (cs.length - s.length))
  | none => (false, cs)

/-- The digits of a constant, and whether they are decimal. -/
def magnitude (cs : Chars) : Option (Bool × Nat) :=
  match cs with
  | '0' :: 'x' :: cs | '0' :: 'X' :: cs => (digits 16 cs).map (false, ·)
  | '0' :: _ => (digits 8 cs).map (false, ·)
  | _ => (digits 10 cs).map (true, ·)

/-- An octal or hexadecimal constant becomes unsigned without a `u` if
    intmax_t does not hold it, a decimal one has no type then. -/
def constant (unsigned decimal : Bool) (n : Nat) : Option Value :=
  if unsigned || n < 2^63 then Value.exact unsigned n
  else if decimal then none else Value.exact true n

/-- A remaining identifier after preprocessing denotes zero. -/
def number (s : String) : Option Value :=
  if macroName s then some ⟨false, 0⟩
  else
    let (unsigned, chars) := unsuffixed s.toList
    (magnitude chars).bind fun (decimal, n) => constant unsigned decimal n

def rank : String → Option Nat
  | "||" => some 1
  | "&&" => some 2
  | "|" => some 3
  | "^" => some 4
  | "&" => some 5
  | "==" | "!=" => some 6
  | "<" | ">" | "<=" | ">=" => some 7
  | "<<" | ">>" => some 8
  | "+" | "-" => some 9
  | "*" | "/" | "%" => some 10
  | _ => none

/-- Bitwise operations on the two's complement of both operands. -/
def bitwise (unsigned : Bool) (f : BitVec 64 → BitVec 64 → BitVec 64) (x y : Int) : Option Value :=
  let r := f (.ofInt 64 x) (.ofInt 64 y)
  Value.make unsigned (if unsigned then r.toNat else r.toInt)

/-- The type of a shift is the one of its left operand. A negative number has
    no left shift; its right shift is arithmetic. -/
def shift (left : Bool) (x : Value) (y : Int) : Option Value := do
  guard (0 ≤ y ∧ y < 64)
  guard (!left || 0 ≤ x.value)
  Value.make x.unsigned (if left then x.value * 2 ^ y.toNat else x.value / 2 ^ y.toNat)

def applyOp (op : String) (x y : Value) : Option Value :=
  let unsigned := x.unsigned || y.unsigned
  let a := x.converted unsigned
  let b := y.converted unsigned
  match op with
  | "||" => some (.truth (x.value != 0 || y.value != 0))
  | "&&" => some (.truth (x.value != 0 && y.value != 0))
  | "|" => bitwise unsigned (· ||| ·) a b
  | "^" => bitwise unsigned (· ^^^ ·) a b
  | "&" => bitwise unsigned (· &&& ·) a b
  | "==" => some (.truth (a == b))
  | "!=" => some (.truth (a != b))
  | "<" => some (.truth (a < b))
  | ">" => some (.truth (a > b))
  | "<=" => some (.truth (a ≤ b))
  | ">=" => some (.truth (a ≥ b))
  | "<<" => shift true x y.value
  | ">>" => shift false x y.value
  | "+" => Value.make unsigned (a + b)
  | "-" => Value.make unsigned (a - b)
  | "*" => Value.make unsigned (a * b)
  | "/" => if b != 0 then Value.make unsigned (a.tdiv b) else none
  | "%" => if b != 0 then (Value.make unsigned (a.tdiv b)).bind fun _ => Value.make unsigned (a.tmod b) else none
  | _ => none

def applyUnary (op : String) (x : Value) : Option Value :=
  match op with
  | "!" => some (.truth (x.value == 0))
  | "-" => Value.make x.unsigned (-x.value)
  | "+" => Value.make x.unsigned x.value
  | "~" => Value.make x.unsigned (-x.value - 1)
  | _ => none

/-- The value of `test ? yes : no` has the common type of both operands. -/
def choose (test yes no : Value) : Option Value :=
  let unsigned := yes.unsigned || no.unsigned
  Value.make unsigned ((if test.value != 0 then yes else no).converted unsigned)

inductive View where
  | scalar (s : String)
  | group (body : Tokens)
  | unary (op : String) (body : Tokens)
  | binary (op : String) (left right : Tokens)
  | choice (test yes no : Tokens)
  deriving Repr

/-- Cut at the first `mark` outside of parentheses. For `:`, each `?`
    before it needs its own. -/
def cut (mark : String) (depth : Nat) (left : Tokens) : Tokens → Option (Tokens × Tokens)
  | [] => none
  | t :: ts =>
    if depth == 0 && t == mark then some (left.reverse, ts)
    else if t == "(" || (t == "?" && mark == ":") then cut mark (depth + 1) (t :: left) ts
    else if t == ")" || t == ":" then
      if depth == 0 then none else cut mark (depth - 1) (t :: left) ts
    else cut mark depth (t :: left) ts

/-- Does an operand end in front of here? If not, `+` and `-` are prefixes. -/
def operand (left : Tokens) : Bool :=
  match left with
  | [] => false
  | t :: _ => !(["(", "!", "~"].contains t || (rank t).isSome)

/-- Record the rightmost operator at the lowest top-level precedence.
    Equal precedence therefore groups to the left. Fail on unbalanced
    parentheses. -/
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
          if depth == 0 && operand left && best.all (fun p => r ≤ p.1) then
            some (r, .binary t left.reverse ts)
          else best
        | none => best
      select depth (t :: left) next ts

def view (ts : Tokens) : Option View := do
  if let some (test, rest) := cut "?" 0 [] ts then
    let (yes, no) ← cut ":" 0 [] rest
    return .choice test yes no
  match ← select 0 [] none ts with
  | some (_, op) => return op
  | none =>
    match ts with
    | [s] => return .scalar s
    | "(" :: body =>
      let ")" :: rev := body.reverse | none
      return .group rev.reverse
    | op :: body => return .unary op body
    | _ => none

def eval : Nat → Tokens → Option Value
  | 0, _ => none
  | fuel + 1, ts => do
    match ← view ts with
    | .scalar s => number s
    | .group body => eval fuel body
    | .unary op body =>
      let x ← eval fuel body
      applyUnary op x
    | .binary op left right =>
      let x ← eval fuel left
      let y ← eval fuel right
      applyOp op x y
    | .choice test yes no =>
      let b ← eval fuel test
      let x ← eval fuel yes
      let y ← eval fuel no
      choose b x y

end Expression
end LCC.Cparser.Preprocess
