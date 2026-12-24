/-
  Functions of <string.h>, and some of <stdio.h> and <stdlib.h>, that write
  memory or return pointers, as an instance of `Writer`. `memcpy` copies what
  is there, also pointers and indeterminate bytes. Overlapping pieces are
  copied as by `memmove`, although C gives no meaning to this for `memcpy`.
-/
import LCC.Cparser.ObjectWriter
import LCC.Cparser.ObjectConsole

namespace LCC.Cparser.CSemantics.Objects.Strings
open Console (take string upTo limit bytesOf ofBytes format answer)

/-- A size, as `size_t` or `int`. -/
def size : Arg → Option Nat
  | .int n => if I32.signed n < 0 then none else some (I32.signed n).toNat
  | .long n => some n.toNat
  | _ => none

/-- A number of the type of the function. -/
def number (sg : Signature) (n : Int) : Effect := { value := .number (answer sg n).value }

/-- A place in the first argument. -/
def here (o : Int) (writes : List (Nat × Int × Piece) := []) : Effect := { value := .pointer 0 o, writes }

def null : Effect := { value := .number Vnullptr }

/-- The difference of the first two bytes that differ, up to a zero if there
    is one in both. -/
def compare : List Byte → List Byte → Int
  | x :: xs, y :: ys => if x != y then (x.toNat : Int) - y.toNat else if x == 0 then 0 else compare xs ys
  | x :: _, [] => x.toNat
  | [], y :: _ => -(y.toNat : Int)
  | [], [] => 0

def differ : List Byte → List Byte → Int
  | x :: xs, y :: ys => if x != y then (x.toNat : Int) - y.toNat else differ xs ys
  | _, _ => 0

/-- The first position from which `p` holds. -/
def search (p : List Byte → Bool) : Nat → List Byte → Option Nat
  | o, [] => if p [] then some o else none
  | o, c :: cs => if p (c :: cs) then some o else search p (o + 1) cs

/-- A byte in memory, without reading more than needed. -/
def seek (i : Nat) (c : Byte) : Nat → Nat → Reader (Option Nat)
  | 0, _ => .done none
  | n+1, o => .read i o fun x => if x == c then .done (some o) else seek i c n (o + 1)

def found : Option Nat → Effect
  | some o => here o
  | none => null

/-- The value of the digits at the start, as `atoi` reads them. -/
def digits (acc : Int) : List Byte → Int
  | [] => acc
  | c :: cs => if 48 ≤ c.toNat && c.toNat ≤ 57 then digits (10 * acc + (c.toNat - 48 : Nat)) cs else acc

def space (c : Byte) : Bool := c.toNat == 32 || (9 ≤ c.toNat && c.toNat ≤ 13)

def decimal (cs : List Byte) : Int :=
  match cs.dropWhile space with
  | 45 :: cs => - digits 0 cs
  | 43 :: cs => digits 0 cs
  | cs => digits 0 cs

def text (i : Nat) : Reader (List Byte) := string i 0 limit []

/-- The bytes of a string with its zero. -/
def closed (cs : List Byte) : Piece := .bytes (cs ++ [0])

def character (n : Int32) : Byte := BitVec.ofNat 8 n.toNat

/-- These functions, and those of `W`. -/
def writer (W : Writer) : Writer := fun name sg args =>
  match name, args with
  | "memcpy", [.pointer, .pointer, n] | "memmove", [.pointer, .pointer, n] =>
      match size n with
      | some n => .done (here 0 [(0, 0, .copy 1 0 n)])
      | none => .fail
  | "memset", [.pointer, .int c, n] =>
      match size n with
      | some n => .done (here 0 [(0, 0, .bytes (List.replicate n (character c)))])
      | none => .fail
  | "memcmp", [.pointer, .pointer, n] =>
      match size n with
      | some n => do
          let xs ← take 0 0 n []
          let ys ← take 1 0 n []
          return number sg (differ xs ys)
      | none => .fail
  | "memchr", [.pointer, .int c, n] =>
      match size n with
      | some n => do return found (← seek 0 (character c) n 0)
      | none => .fail
  | "strcpy", [.pointer, .pointer] => do return here 0 [(0, 0, closed (← text 1))]
  | "stpcpy", [.pointer, .pointer] => do
      let cs ← text 1
      return here cs.length [(0, 0, closed cs)]
  | "strncpy", [.pointer, .pointer, n] =>
      match size n with
      | some n => do
          let cs ← upTo 1 0 n []
          return here 0 [(0, 0, .bytes (cs ++ List.replicate (n - cs.length) 0))]
      | none => .fail
  | "strcat", [.pointer, .pointer] => do
      let xs ← text 0
      let ys ← text 1
      return here 0 [(0, xs.length, closed ys)]
  | "strncat", [.pointer, .pointer, n] =>
      match size n with
      | some n => do
          let xs ← text 0
          let ys ← upTo 1 0 n []
          return here 0 [(0, xs.length, closed ys)]
      | none => .fail
  | "strcmp", [.pointer, .pointer] => do return number sg (compare (← text 0) (← text 1))
  | "strncmp", [.pointer, .pointer, n] =>
      match size n with
      | some n => do return number sg (compare (← upTo 0 0 n []) (← upTo 1 0 n []))
      | none => .fail
  | "strchr", [.pointer, .int c] => do
      return found (search (·.head? == some (character c)) 0 ((← text 0) ++ [0]))
  | "strrchr", [.pointer, .int c] => do
      let cs := (← text 0) ++ [0]
      return found ((search (·.head? == some (character c)) 0 cs.reverse).map (cs.length - 1 - ·))
  | "strstr", [.pointer, .pointer] => do
      let xs ← text 0
      let ys ← text 1
      return found (search (ys.isPrefixOf ·) 0 xs)
  | "strspn", [.pointer, .pointer] => do
      let xs ← text 0
      let ys ← text 1
      return number sg (xs.takeWhile ys.contains).length
  | "strcspn", [.pointer, .pointer] => do
      let xs ← text 0
      let ys ← text 1
      return number sg (xs.takeWhile fun c => !ys.contains c).length
  | "sprintf", .pointer :: .pointer :: _ => do
      let f ← text 1
      let out ← format args (f.length + 1) 2 (ofBytes f) []
      return { number sg out.length with writes := [(0, 0, closed (bytesOf (String.ofList out)))] }
  | "snprintf", .pointer :: n :: .pointer :: _ =>
      match size n with
      | some n => do
          let f ← text 2
          let out ← format args (f.length + 1) 3 (ofBytes f) []
          let shown := bytesOf (String.ofList (out.take (n - 1)))
          return { number sg out.length with writes := if n = 0 then [] else [(0, 0, closed shown)] }
      | none => .fail
  | "atoi", [.pointer] | "atol", [.pointer] => do
      let n := decimal (← text 0)
      if I32.min_signed ≤ n ∧ n ≤ I32.max_signed then return number sg n else .fail
  | "abs", [.int n] => if I32.signed n = I32.min_signed then .fail else .done (number sg (I32.signed n).natAbs)
  | "toupper", [.int n] =>
      .done (number sg (if 97 ≤ I32.signed n ∧ I32.signed n ≤ 122 then I32.signed n - 32 else I32.signed n))
  | "tolower", [.int n] =>
      .done (number sg (if 65 ≤ I32.signed n ∧ I32.signed n ≤ 90 then I32.signed n + 32 else I32.signed n))
  | _, _ => W name sg args

/-- The console functions too. -/
def console : Writer := writer Console.library.writer

theorem natural : console.model.Natural := console.natural

end LCC.Cparser.CSemantics.Objects.Strings
