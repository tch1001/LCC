/-
  Some functions of the C library that write to the console or read strings,
  as an instance of `Library`. Their lines are the bytes that they print.
  Formatting is that of CompCert's reference interpreter.
-/
import LCC.Cparser.ObjectModel
import LCC.Driver.Interp

namespace LCC.Cparser.CSemantics.Objects.Console
open LCC.Interp (PrintfConversion parse_printf_conversion format_printf_value)

/-- The next `n` bytes. -/
def take (i : Nat) (o : Int) : Nat → List Byte → Reader (List Byte)
  | 0, acc => .done acc.reverse
  | n+1, acc => .read i o fun c => take i (o + 1) n (c :: acc)

/-- The bytes before the next zero. Longer strings than the bound are an error. -/
def string (i : Nat) (o : Int) : Nat → List Byte → Reader (List Byte)
  | 0, _ => .fail
  | n+1, acc => .read i o fun c =>
      if c == 0 then .done acc.reverse else string i (o + 1) n (c :: acc)

/-- At most `n` bytes, up to a zero. -/
def upTo (i : Nat) (o : Int) : Nat → List Byte → Reader (List Byte)
  | 0, acc => .done acc.reverse
  | n+1, acc => .read i o fun c =>
      if c == 0 then .done acc.reverse else upTo i (o + 1) n (c :: acc)

/-- The longest string that is read. -/
def limit : Nat := 2 ^ 32

/-- Print these bytes and return a number. -/
def answer (sg : Signature) (n : Int) (output : Option (String × List Byte) := none) : Answer where
  value := match sg.sig_res with
    | .Xlong => .Vlong (I64.repr n)
    | _ => .Vint (I32.repr n)
  output := output.map fun (name, bytes) => (name, bytes.map fun c => .EVint (I32.repr c.toNat))

def _root_.LCC.Cparser.CSemantics.Objects.Arg.number : Arg → Option Int
  | .int n => some (I32.signed n)
  | .long n => some (I64.signed n)
  | _ => none

def bytesOf (s : String) : List Byte := s.toList.map fun c => BitVec.ofNat 8 c.toNat

def ofBytes (cs : List Byte) : List Char := cs.map fun c => Char.ofNat c.toNat

/-- One conversion of a value that is no pointer. The kind of the argument must
    be the one that the conversion asks for. -/
def convert (c : PrintfConversion) (a : Arg) : Option String :=
  let long := ["l", "ll", "j", "z", "t"].contains c.length
  let short := ["", "h", "hh"].contains c.length
  let format (v : Val) (length : String) := format_printf_value 0 Mem.empty { c with length } v
  match c.conversion, a with
  | 'd', .int n | 'i', .int n | 'u', .int n | 'o', .int n | 'x', .int n | 'X', .int n =>
      if short then some (format (.Vint n) "") else none
  | 'd', .long n | 'i', .long n | 'u', .long n | 'o', .long n | 'x', .long n | 'X', .long n =>
      if long then some (format (.Vlong n) "ll") else none
  | 'c', .int n => if c.length == "" then some (format (.Vint n) "") else none
  | 'f', .float x | 'e', .float x | 'E', .float x | 'g', .float x | 'G', .float x | 'a', .float x =>
      if ["", "l"].contains c.length then some (format (.Vfloat x) "") else none
  | _, _ => none

/-- A string in a field. -/
def field (c : PrintfConversion) (s : List Char) : List Char :=
  let s := match c.precision with | some n => s.take n | none => s
  let pad := List.replicate (c.width.getD 0 - s.length) ' '
  if c.flags.contains '-' then s ++ pad else pad ++ s

/-- The text of a format with its arguments. The first number bounds the
    pieces that are left, the second is the place of the next argument. -/
def format (args : List Arg) : Nat → Nat → List Char → List Char → Reader (List Char)
  | 0, _, _, _ => .fail
  | _+1, _, [], acc => .done acc.reverse
  | n+1, i, '%' :: cs, acc =>
      match parse_printf_conversion cs with
      | none => .fail
      | some (c, rest) =>
          if c.conversion == '%' then format args n i rest ('%' :: acc)
          else match args[i]? with
            | none => .fail
            | some .pointer =>
                if c.conversion == 's' && c.length == "" then
                  (match c.precision with
                    | some n => upTo i 0 n []
                    | none => string i 0 limit []).bind fun s =>
                    format args n (i + 1) rest ((field c (ofBytes s)).reverse ++ acc)
                else .fail
            | some a =>
                match convert c a with
                | none => .fail
                | some s => format args n (i + 1) rest (s.toList.reverse ++ acc)
  | n+1, i, c :: cs, acc => format args n i cs (c :: acc)

/-- `write`, `strlen`, `puts`, `putchar` and `printf`. -/
def library : Library := fun name sg args =>
  match name, args with
  | "write", [.int fd, .pointer, a] =>
      match a.number with
      | none => .fail
      | some n =>
          if fd == I32.repr 1 && decide (0 ≤ n) then
            (take 1 0 n.toNat []).bind fun cs => .done (answer sg n (some (name, cs)))
          else .fail
  | "strlen", [.pointer] => (string 0 0 limit []).bind fun cs => .done (answer sg cs.length)
  | "puts", [.pointer] =>
      (string 0 0 limit []).bind fun cs => .done (answer sg (cs.length + 1) (some (name, cs ++ [10])))
  | "putchar", [.int n] =>
      .done (answer sg (n.toNat % 256) (some (name, [BitVec.ofNat 8 n.toNat])))
  | "printf", .pointer :: _ =>
      (string 0 0 limit []).bind fun cs =>
        (format args (cs.length + 1) 1 (ofBytes cs) []).bind fun out =>
          .done (answer sg out.length (some (name, out.map fun c => BitVec.ofNat 8 c.toNat)))
  | _, _ => .fail

/-- The model for the typed program. -/
def model : Model := library.model

/-- Everything printed, in order. -/
def printed (t : Trace) : List Nat := t.flatMap fun
  | .Event_annot _ args => args.map fun | .EVint n => n.toNat | _ => 0
  | _ => []

theorem natural : model.Natural := library.natural
theorem «local» : model.Local := library.local

end LCC.Cparser.CSemantics.Objects.Console
