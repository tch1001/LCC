/-
  LCC — Lean C Compiler
  Port of the source-level parts of CompCert's `lib/Camlcoq.ml`.

  CompCert's extracted OCaml uses Camlcoq for conversions between Coq's
  `nat`/`positive`/`Z` values and host integers, and for global atom tables.
  Lean already has exact `Nat`/`Int` arithmetic and the compiler's `Pos`
  representation, so the conversion layer is small.  Atom allocation is
  threaded through `AtomState` rather than hidden in process-global mutable
  hash tables; this makes the behavior explicit to callers and testable.

  The floating-point bit conversions from the OCaml runtime are subsumed by
  `LCC.Floats`'s explicit `to_bits`/`of_bits` bijections and are not duplicated
  here.
-/
import LCC.Lib.Positive
import LCC.Lib.Integers

namespace LCC
namespace Camlcoq

/-! ## Coq `nat` -/

namespace Nat

def toInt (n : _root_.Nat) : Int := Int.ofNat n

def toInt32 (n : _root_.Nat) : Int32 := I32.repr (Int.ofNat n)

def ofInt (n : Int) : _root_.Nat := n.toNat

def ofInt32 (n : Int32) : _root_.Nat := n.toNat

end Nat

/-! ## Coq `positive` -/

namespace P

abbrev t := LCC.Pos

def one : t := .xH

def succ : t → t := LCC.Pos.succ

private def predPos : t → t
  | .xH => .xH
  | .xI p => .xO p
  | .xO .xH => .xH
  | .xO p => .xI (predPos p)

def pred : t → t := predPos

def eq (x y : t) : Bool := x.toNat == y.toNat

def lt (x y : t) : Bool := x.toNat < y.toNat

def gt (x y : t) : Bool := x.toNat > y.toNat

def le (x y : t) : Bool := x.toNat ≤ y.toNat

def ge (x y : t) : Bool := x.toNat ≥ y.toNat

def compare (x y : t) : Int :=
  match compareOfLessAndEq x.toNat y.toNat with
  | .lt => -1
  | .eq => 0
  | .gt => 1

def toInt (p : t) : Int := Int.ofNat p.toNat

/- Invalid non-positive inputs are totalized to `xH`; source OCaml callers
   only invoke this conversion with positive integers. -/
def ofInt (n : Int) : t := LCC.Pos.ofNat n.toNat

def toInt32 (p : t) : Int32 := I32.repr (Int.ofNat p.toNat)

def ofInt32 (n : Int32) : t := LCC.Pos.ofNat n.toNat

def toInt64 (p : t) : Int64 := I64.repr (Int.ofNat p.toNat)

def ofInt64 (n : Int64) : t := LCC.Pos.ofNat n.toNat

end P

/-! ## Coq `N` -/

inductive N : Type where
  | N0
  | Npos (p : P.t)
  deriving DecidableEq, Repr, Inhabited

namespace N

def zero : N := .N0

def one : N := .Npos P.one

def toInt : N → Int
  | .N0 => 0
  | .Npos p => P.toInt p

def ofInt (n : Int) : N :=
  if n = 0 then .N0 else if n > 0 then .Npos (P.ofInt n) else .N0

def toInt32 : N → Int32
  | .N0 => I32.repr 0
  | .Npos p => P.toInt32 p

def ofInt32 (n : Int32) : N :=
  if n.toNat = 0 then .N0 else .Npos (P.ofInt32 n)

def toInt64 : N → Int64
  | .N0 => I64.repr 0
  | .Npos p => P.toInt64 p

def ofInt64 (n : Int64) : N :=
  if n.toNat = 0 then .N0 else .Npos (P.ofInt64 n)

def eq (x y : N) : Bool := x.toInt == y.toInt

def lt (x y : N) : Bool := x.toInt < y.toInt

def gt (x y : N) : Bool := x.toInt > y.toInt

def le (x y : N) : Bool := x.toInt ≤ y.toInt

def ge (x y : N) : Bool := x.toInt ≥ y.toInt

def compare (x y : N) : Int :=
  match compareOfLessAndEq x.toInt y.toInt with
  | .lt => -1
  | .eq => 0
  | .gt => 1

end N

/-! ## Coq `Z` -/

inductive Z : Type where
  | Z0
  | Zpos (p : P.t)
  | Zneg (p : P.t)
  deriving DecidableEq, Repr, Inhabited

namespace Z

def zero : Z := .Z0

def one : Z := .Zpos P.one

def mone : Z := .Zneg P.one

def toInt : Z → Int
  | .Z0 => 0
  | .Zpos p => P.toInt p
  | .Zneg p => -(P.toInt p)

def ofSInt (n : Int) : Z :=
  if n = 0 then .Z0 else if n > 0 then .Zpos (P.ofInt n) else .Zneg (P.ofInt (-n))

def ofUInt (n : Int) : Z :=
  if n = 0 then .Z0 else .Zpos (P.ofInt n)

def succ (z : Z) : Z := ofSInt (z.toInt + 1)

def pred (z : Z) : Z := ofSInt (z.toInt - 1)

def neg (z : Z) : Z := ofSInt (-z.toInt)

def add (x y : Z) : Z := ofSInt (x.toInt + y.toInt)

def sub (x y : Z) : Z := ofSInt (x.toInt - y.toInt)

def mul (x y : Z) : Z := ofSInt (x.toInt * y.toInt)

def div (x y : Z) : Z := ofSInt (x.toInt / y.toInt)

def modulo (x y : Z) : Z := ofSInt (x.toInt % y.toInt)

def eq (x y : Z) : Bool := x.toInt == y.toInt

def lt (x y : Z) : Bool := x.toInt < y.toInt

def gt (x y : Z) : Bool := x.toInt > y.toInt

def le (x y : Z) : Bool := x.toInt ≤ y.toInt

def ge (x y : Z) : Bool := x.toInt ≥ y.toInt

def compare (x y : Z) : Int :=
  match compareOfLessAndEq x.toInt y.toInt with
  | .lt => -1
  | .eq => 0
  | .gt => 1

def max (x y : Z) : Z := if x.toInt ≥ y.toInt then x else y

def min (x y : Z) : Z := if x.toInt ≤ y.toInt then x else y

def ofN : N → Z
  | .N0 => .Z0
  | .Npos p => .Zpos p

def toInt32 (z : Z) : Int32 := I32.repr z.toInt

def ofSInt32 (n : Int32) : Z := ofSInt (I32.signed n)

def ofUInt32 (n : Int32) : Z := ofUInt (I32.unsigned n)

def toInt64 (z : Z) : Int64 := I64.repr z.toInt

def ofSInt64 (n : Int64) : Z := ofSInt (I64.signed n)

def ofUInt64 (n : Int64) : Z := ofUInt (I64.unsigned n)

def dec (z : Z) : String := toString z.toInt

def hex (z : Z) : String :=
  if z.toInt < 0 then
    "-" ++ String.ofList (Nat.toDigits 16 (-z.toInt).toNat)
  else
    String.ofList (Nat.toDigits 16 z.toInt.toNat)

def isPower2 (z : Z) : Bool :=
  if z.toInt ≤ 0 then false
  else
    let n := z.toInt.toNat
    n &&& (n - 1) = 0

end Z

/-! ## Names used by extracted integer code -/

def camlintOfCoqint (n : Int32) : Int32 := n

def coqintOfCamlint (n : Int32) : Int32 := n

def camlint64OfCoqint (n : Int64) : Int64 := n

def coqintOfCamlint64 (n : Int64) : Int64 := n

def camlint64OfPtrofs (n : Ptrofs) : Int64 := n

/-! ## Atoms -/

structure AtomState : Type where
  atomOfString : List (String × P.t) := []
  stringOfAtom : List (P.t × String) := []
  nextAtom : P.t := P.one
  useCanonicalAtoms : Bool := false
  deriving Inhabited

def emptyAtomState : AtomState := {}

private def appendBitsPos : Nat → Nat → P.t → P.t
  | 0, _, p => p
  | bits + 1, n, p =>
      let tail := appendBitsPos bits (n / 2) p
      if n % 2 = 0 then .xO tail else .xI tail

private def appendCharPos (c : Char) (p : P.t) : P.t :=
  let code := c.toNat
  if '0'.toNat ≤ code ∧ code ≤ '9'.toNat then
    appendBitsPos 6 (code - '0'.toNat) p
  else if 'a'.toNat ≤ code ∧ code ≤ 'z'.toNat then
    appendBitsPos 6 (code - 'a'.toNat + 10) p
  else if 'A'.toNat ≤ code ∧ code ≤ 'Z'.toNat then
    appendBitsPos 6 (code - 'A'.toNat + 36) p
  else if code = '_'.toNat then
    appendBitsPos 6 62 p
  else
    appendBitsPos 6 63 (appendBitsPos 8 code p)

def posOfString (s : String) : P.t :=
  s.toList.reverse.foldl (fun p c => appendCharPos c p) P.one

def firstUnusedIdent (st : AtomState) : P.t :=
  if st.useCanonicalAtoms then P.ofInt 128 else st.nextAtom

private def findAtom (s : String) : List (String × P.t) → Option P.t
  | [] => none
  | (name, atom) :: rest => if name == s then some atom else findAtom s rest

private def findString (a : P.t) : List (P.t × String) → Option String
  | [] => none
  | (atom, name) :: rest => if atom == a then some name else findString a rest

def internString (st : AtomState) (s : String) : P.t × AtomState :=
  match findAtom s st.atomOfString with
  | some atom => (atom, st)
  | none =>
      let atom := if st.useCanonicalAtoms then posOfString s else st.nextAtom
      (atom,
        { st with
          atomOfString := (s, atom) :: st.atomOfString
          stringOfAtom := (atom, s) :: st.stringOfAtom
          nextAtom := P.succ atom })

def externAtom (st : AtomState) (a : P.t) : String :=
  match findString a st.stringOfAtom with
  | some s => s
  | none => "$" ++ toString a.toNat

def setCanonicalAtoms (enabled : Bool) (st : AtomState) : AtomState :=
  { st with useCanonicalAtoms := enabled }

/-! ## Focused contracts -/

#guard P.toInt (posOfString "") == 1
#guard P.toInt (posOfString "0") == 64
#guard P.toInt (posOfString "a") == 74
#guard (externAtom {} (P.ofInt 37)) == "$37"
#guard let (a, st) := internString {} "main"; externAtom st a == "main"
#guard let (a, st) := internString {} "main"; let (b, _) := internString st "main"; a == b
#guard Z.dec (Z.ofSInt (-12)) == "-12"

end Camlcoq
end LCC
