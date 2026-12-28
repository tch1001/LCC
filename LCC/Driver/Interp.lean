/-
  LCC — Lean C Compiler
  Port of the executable, source-level parts of `driver/Interp.ml`.

  CompCert's OCaml interpreter keeps its configuration, formatter state, and
  external world in process-global references.  This port makes those pieces
  explicit.  The semantic transition relation and its verified executable
  animation remain in `Csem`/`Cexec`; this module supplies the interpreter's
  event/world adapter, main-function fixup, and non-exiting step result.
-/
import LCC.Cfrontend.Cexec
import LCC.Cfrontend.PrintCsyntax
import LCC.Backend.PrintAST
import LCC.Backend.PrintAsmaux

namespace LCC
namespace Interp

open Ctypes Csyntax Csem

/-! ## Interpreter configuration and event rendering -/

inductive Mode : Type where
  | First
  | Random
  | All
  deriving DecidableEq, Repr, Inhabited

structure Config : Type where
  trace : Nat := 1
  mode : Mode := .First
  deriving Repr, Inhabited

private def signedWithPlus (n : Int) : String :=
  if n < 0 then toString n else "+" ++ toString n

/-- Render an identifier and pointer offset as used by `print_id_ofs`. -/
def print_id_ofs (atom : Ident → String) (id : Ident) (ofs : Ptrofs) : String :=
  let n := I64.signed ofs
  " " ++ atom id ++ if n = 0 then "" else signedWithPlus n

/-- Render an observable event value without exposing raw memory blocks. -/
def print_eventval (atom : Ident → String) : Eventval → String
  | .EVint n => PrintAsmaux.coqint n
  | .EVfloat f => PrintAsmaux.float_F15 f
  | .EVsingle f => PrintAsmaux.single_F15 f
  | .EVlong n => PrintAsmaux.coqint64 n ++ "LL"
  | .EVptr_global id ofs => "&" ++ print_id_ofs atom id ofs

private def joinEventvals (atom : Ident → String) : List Eventval → String
  | [] => ""
  | v :: vs =>
      print_eventval atom v ++
        (if vs.isEmpty then "" else ", " ++ joinEventvals atom vs)

/-- Render an observable event in the format used by the CompCert interpreter. -/
def print_event (atom : Ident → String) : Event → String
  | .Event_syscall id args res =>
      "extcall " ++ id ++ "(" ++ joinEventvals atom args ++ ") -> " ++
        print_eventval atom res
  | .Event_vload chunk id ofs res =>
      "volatile load " ++ PrintAST.name_of_chunk chunk ++ "[&" ++ atom id ++
        signedWithPlus (I64.signed ofs) ++ "] -> " ++ print_eventval atom res
  | .Event_vstore chunk id ofs arg =>
      "volatile store " ++ PrintAST.name_of_chunk chunk ++ "[&" ++ atom id ++
        signedWithPlus (I64.signed ofs) ++ "] <- " ++ print_eventval atom arg
  | .Event_annot text args =>
      "annotation \"" ++ text ++ "\" " ++ joinEventvals atom args

def print_event_list (atom : Ident → String) (events : Trace) : String :=
  String.intercalate ", " (events.map (print_event atom))

/-! ## Event/world replay -/

/-- Apply the memory effect of one recorded world action. -/
private def applyWorldAction (ge : Csem.genv) : WorldAction → Mem → Option Mem
  | .vstore chunk id ofs ev, m => do
      let b ← Genv.find_symbol ge.genv_genv id
      let v ← Cexec.val_of_eventval ge ev (type_of_chunk chunk)
      Mem.store chunk m b (POfs.unsigned ofs) v
  | _, m => some m

/- World histories are newest-first (`Determinism.World.after` prepends), so
  the recursive order below replays the oldest action before the newest. -/
private def memoryAfter (ge : Csem.genv) (base : Mem) : List WorldAction → Option Mem
  | [] => some base
  | action :: history => do
      let m ← memoryAfter ge base history
      applyWorldAction ge action m

/-- Build the deterministic world used by the interpreter.

    The Lean `World` interface records completed stores in its history rather
    than closing over a mutable memory.  `memoryAfter` reconstructs the source
    interpreter's current world memory from that history, preserving the
    volatile-load/store behavior while keeping the definition pure. -/
def world (ge : Csem.genv) (base : Mem) : World where
  io := fun _ _ _ => none
  vload := fun history chunk id ofs => do
    let m ← memoryAfter ge base history
    let b ← Genv.find_symbol ge.genv_genv id
    let v ← Mem.load chunk m b (POfs.unsigned ofs)
    Cexec.eventval_of_val ge v (type_of_chunk chunk)
  vstore := fun history chunk id ofs ev => do
    let m ← memoryAfter ge base history
    let b ← Genv.find_symbol ge.genv_genv id
    let v ← Cexec.val_of_eventval ge ev (type_of_chunk chunk)
    let _ ← Mem.store chunk m b (POfs.unsigned ofs) v
    some ()
  history := []

/-- Replay a finite event trace, returning `none` when the world rejects it. -/
def do_event (w : World) : Event → Option World
  | .Event_vstore chunk id ofs value =>
      nextworld_vstore w chunk id ofs value
  | _ => some w

def do_events (w : World) : Trace → Option World
  | [] => some w
  | event :: events => do
      let w' ← do_event w event
      do_events w' events

/-! ## Reading C strings from memory -/

/-- Read a NUL-terminated byte string through an abstract byte loader.

    This is the total counterpart of `Interp.ml`'s local recursive
    `extract_string` worker.  `fuel` bounds the number of bytes inspected,
    including the terminating NUL; exhaustion, an unreadable byte, or a
    value outside the unsigned-byte range all return `none`.  Keeping the
    loader abstract makes the termination boundary independently testable. -/
def extract_string_with (fuel : Nat) (loadByte : Int → Option Nat)
    (start : Int) : Option String :=
  let rec loop : Nat → Int → List Char → Option String
    | 0, _, _ => none
    | fuel + 1, ofs, chars => do
        let byte ← loadByte ofs
        if byte = 0 then
          some (String.ofList chars.reverse)
        else if byte < 256 then
          loop fuel (ofs + 1) (Char.ofNat byte :: chars)
        else
          none
  loop fuel start []

/-- `Interp.ml`'s `extract_string`, with an explicit byte bound so malformed
    or unterminated memory cannot introduce partial recursion. -/
def extract_string (fuel : Nat) (m : Mem) (blk : Block) (ofs : Ptrofs) :
    Option String :=
  extract_string_with fuel (fun pos => do
    let value ← Mem.load .Mint8unsigned m blk pos
    match value with
    | .Vint byte => some byte.toNat
    | _ => none) (POfs.unsigned ofs)

/-! ## Pure `printf` formatting -/

/-- One conversion recognized by `Interp.ml`'s `re_conversion`. -/
structure PrintfConversion where
  flags : List Char
  width : Option Nat
  precision : Option Nat
  length : String
  conversion : Char
  deriving Repr, DecidableEq

private def decimalOfChars (chars : List Char) : Nat :=
  chars.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

private def isPrintfFlag (c : Char) : Bool :=
  c == '-' || c == '+' || c == '0' || c == '#' || c == ' '

private def isPrintfConversion (c : Char) : Bool :=
  "aAcdeEfgGinopsuxX%".toList.contains c

/-- Parse the characters after a percent sign using the same grammar as the
    OCaml regular expression: flags, decimal width, optional precision,
    optional C length modifier, then one ISO C99 conversion character. -/
def parse_printf_conversion (chars : List Char) :
    Option (PrintfConversion × List Char) :=
  let (flags, afterFlags) := chars.span isPrintfFlag
  let (widthChars, afterWidth) := afterFlags.span Char.isDigit
  let width := if widthChars.isEmpty then none else some (decimalOfChars widthChars)
  let (precision, afterPrecision) : Option Nat × List Char :=
    match afterWidth with
    | '.' :: rest =>
        let (digits, rest') := rest.span Char.isDigit
        (some (decimalOfChars digits), rest')
    | _ => (none, afterWidth)
  let (length, afterLength) : String × List Char :=
    match afterPrecision with
    | 'h' :: 'h' :: rest => ("hh", rest)
    | 'l' :: 'l' :: rest => ("ll", rest)
    | c :: rest =>
        if "lhjztL".toList.contains c then (String.ofList [c], rest)
        else ("", afterPrecision)
    | [] => ("", [])
  match afterLength with
  | conversion :: rest =>
      if isPrintfConversion conversion then
        let spec : PrintfConversion :=
          { flags := flags
            width := width
            precision := precision
            length := length
            conversion := conversion }
        some (spec, rest)
      else
        none
  | [] => none

private def repeatChar (c : Char) (count : Nat) : String :=
  String.ofList (List.replicate count c)

private def upperHexDigit : Char → Char
  | 'a' => 'A'
  | 'b' => 'B'
  | 'c' => 'C'
  | 'd' => 'D'
  | 'e' => 'E'
  | 'f' => 'F'
  | c => c

private def unsignedDigits (base : Nat) (upper : Bool) (value : Nat) : String :=
  let chars := Nat.toDigits base value
  let chars := if chars.isEmpty then ['0'] else chars
  String.ofList (if upper then chars.map upperHexDigit else chars)

private def conversionDigits (spec : PrintfConversion) (base : Nat)
    (upper : Bool) (value : Nat) : String :=
  let raw := unsignedDigits base upper value
  match spec.precision with
  | some 0 => if value = 0 then "" else raw
  | some precision => repeatChar '0' (precision - raw.length) ++ raw
  | none => raw

private def applyNumericWidth (spec : PrintfConversion) (sign leader digits : String) : String :=
  let core := sign ++ leader ++ digits
  let width := spec.width.getD 0
  let padding := width - core.length
  if spec.flags.contains '-' then
    core ++ repeatChar ' ' padding
  else if spec.flags.contains '0' && spec.precision.isNone then
    sign ++ leader ++ repeatChar '0' padding ++ digits
  else
    repeatChar ' ' padding ++ core

private def applyTextWidth (spec : PrintfConversion) (text : String) : String :=
  let padding := spec.width.getD 0 - text.length
  if spec.flags.contains '-' then text ++ repeatChar ' ' padding
  else repeatChar ' ' padding ++ text

private def floatSign (spec : PrintfConversion) (negative : Bool) : String :=
  if negative then "-"
  else if spec.flags.contains '+' then "+"
  else if spec.flags.contains ' ' then " "
  else ""

/-- Width handling for C floating conversions.  Unlike integer conversions,
    an explicit precision does not disable zero padding.  The `0x` leader of
    `%a` stays before that padding, while infinities and NaNs are always padded
    with spaces by the C runtime. -/
private def applyFloatWidth (spec : PrintfConversion) (special : Bool)
    (sign leader digits : String) : String :=
  let core := sign ++ leader ++ digits
  let padding := spec.width.getD 0 - core.length
  if spec.flags.contains '-' then
    core ++ repeatChar ' ' padding
  else if spec.flags.contains '0' && !special then
    sign ++ leader ++ repeatChar '0' padding ++ digits
  else
    repeatChar ' ' padding ++ core

/-- Round `numerator / denominator` to the nearest natural, resolving exact
    halves toward an even result.  All uses below provide a positive power of
    two as `denominator`. -/
private def roundNatDivEven (numerator denominator : Nat) : Nat :=
  let quotient := numerator / denominator
  let remainder := numerator % denominator
  if denominator < 2 * remainder ||
      (denominator = 2 * remainder && quotient % 2 = 1) then
    quotient + 1
  else
    quotient

private def paddedNatDigits (base width value : Nat) : List Char :=
  let digits := Nat.toDigits base value
  let digits := if digits.isEmpty then ['0'] else digits
  List.replicate (width - digits.length) '0' ++ digits

/-- Exact `round (m * 2^e * 10^precision)` using only natural arithmetic. -/
private def scaledFixed (precision m : Nat) (e : Int) : Nat :=
  if e ≥ 0 then
    m * 2 ^ e.toNat * 10 ^ precision
  else
    let denominatorBits := (-e).toNat
    if denominatorBits ≤ precision then
      m * 5 ^ denominatorBits * 10 ^ (precision - denominatorBits)
    else
      roundNatDivEven (m * 5 ^ precision) (2 ^ (denominatorBits - precision))

private def formatFixedMagnitude (precision : Nat) (alternate : Bool)
    (m : Nat) (e : Int) : String :=
  let digits := paddedNatDigits 10 (precision + 1) (scaledFixed precision m e)
  let integerLength := digits.length - precision
  let integerPart := String.ofList (digits.take integerLength)
  if precision = 0 then
    integerPart ++ if alternate then "." else ""
  else
    integerPart ++ "." ++ String.ofList (digits.drop integerLength)

private def decimalExponent (upper : Bool) (exponent : Int) : String :=
  let magnitude := exponent.natAbs
  let digits := (if magnitude < 10 then "0" else "") ++ toString magnitude
  (if upper then "E" else "e") ++ (if exponent < 0 then "-" else "+") ++ digits

private def roundedDecimalDigits (precision m : Nat) (e : Int) : List Nat × Int :=
  let (digits, exponent) := PrintAsmaux.FloatFormat.digitsOf m e
  PrintAsmaux.FloatFormat.roundTo precision digits exponent

private def padDecimalDigits (precision : Nat) (digits : List Nat) : List Nat :=
  digits ++ List.replicate (precision - digits.length) 0

private def formatScientificMagnitude (precision : Nat) (alternate upper zero : Bool)
    (m : Nat) (e : Int) : String :=
  let significant := precision + 1
  let (digits, exponent) :=
    if zero then ([0], 0) else roundedDecimalDigits significant m e
  let digits := padDecimalDigits significant digits
  let leading := PrintAsmaux.FloatFormat.digitsToString (digits.take 1)
  let fractional := digits.drop 1
  let decimal :=
    if precision = 0 then
      if alternate then "." else ""
    else
      "." ++ PrintAsmaux.FloatFormat.digitsToString fractional
  leading ++ decimal ++ decimalExponent upper exponent

private def formatGeneralMagnitude (precision : Nat) (alternate upper zero : Bool)
    (m : Nat) (e : Int) : String :=
  let precision := if precision = 0 then 1 else precision
  if zero then
    if alternate then "0." ++ repeatChar '0' (precision - 1) else "0"
  else
    let (digits, exponent) := roundedDecimalDigits precision m e
    let digits := padDecimalDigits precision digits
    let digits := if alternate then digits else PrintAsmaux.FloatFormat.stripZeros digits
    if exponent < -4 || (precision : Int) ≤ exponent then
      let leading := PrintAsmaux.FloatFormat.digitsToString (digits.take 1)
      let fractional := digits.drop 1
      let decimal :=
        if fractional.isEmpty then
          if alternate then "." else ""
        else
          "." ++ PrintAsmaux.FloatFormat.digitsToString fractional
      leading ++ decimal ++ decimalExponent upper exponent
    else if exponent ≥ 0 then
      let integerLength := exponent.toNat + 1
      let integerDigits :=
        digits.take integerLength ++ List.replicate (integerLength - digits.length) 0
      let fractional := digits.drop integerLength
      let decimal :=
        if fractional.isEmpty then
          if alternate then "." else ""
        else
          "." ++ PrintAsmaux.FloatFormat.digitsToString fractional
      PrintAsmaux.FloatFormat.digitsToString integerDigits ++ decimal
    else
      "0." ++ repeatChar '0' ((-exponent).toNat - 1) ++
        PrintAsmaux.FloatFormat.digitsToString digits

private def formatHexExponent (exponent : Int) : String :=
  "p" ++ (if exponent < 0 then "-" else "+") ++ toString exponent.natAbs

/-- C `%a` magnitude for a binary64 value.  Thirteen hexadecimal fractional
    digits encode all 52 fraction bits.  An omitted precision strips only
    trailing zero nibbles; an explicit precision rounds halves to even and
    then prints exactly that many digits. -/
private def formatHexMagnitude (precision : Option Nat) (alternate zero : Bool)
    (m : Nat) (e : Int) : String :=
  let precisionValue := precision.getD 13
  let fractionBits := 4 * precisionValue
  let roundedMantissa :=
    if fractionBits < 52 then
      roundNatDivEven m (2 ^ (52 - fractionBits))
    else
      m * 2 ^ (fractionBits - 52)
  let digits := paddedNatDigits 16 (precisionValue + 1) roundedMantissa
  let leading := String.ofList (digits.take 1)
  let fractional := digits.drop 1
  let fractional :=
    if precision.isSome then fractional
    else fractional.reverse.dropWhile (· = '0') |>.reverse
  let decimal :=
    if fractional.isEmpty then
      if alternate then "." else ""
    else
      "." ++ String.ofList fractional
  let exponent : Int :=
    if zero then 0
    else if m < 2 ^ 52 then -1022
    else e + 52
  leading ++ decimal ++ formatHexExponent exponent

private def formatFiniteFloat (spec : PrintfConversion) (negative zero : Bool)
    (m : Nat) (e : Int) : String :=
  let alternate := spec.flags.contains '#'
  let sign := floatSign spec negative
  match spec.conversion with
  | 'f' =>
      let magnitude := formatFixedMagnitude (spec.precision.getD 6) alternate m e
      applyFloatWidth spec false sign "" magnitude
  | 'e' | 'E' =>
      let magnitude := formatScientificMagnitude (spec.precision.getD 6) alternate
        (spec.conversion = 'E') zero m e
      applyFloatWidth spec false sign "" magnitude
  | 'g' | 'G' =>
      let magnitude := formatGeneralMagnitude (spec.precision.getD 6) alternate
        (spec.conversion = 'G') zero m e
      applyFloatWidth spec false sign "" magnitude
  | 'a' =>
      let magnitude := formatHexMagnitude spec.precision alternate zero m e
      applyFloatWidth spec false sign "0x" magnitude
  | _ => "<unrecognized format>"

private def formatFloat (spec : PrintfConversion) (value : Float) : String :=
  match value with
  | .B754_zero negative => formatFiniteFloat spec negative true 0 0
  | .B754_finite negative mantissa exponent _ =>
      formatFiniteFloat spec negative false mantissa.toNat exponent
  | .B754_infinity negative =>
      let text := if spec.conversion = 'E' || spec.conversion = 'G' then "INF" else "inf"
      applyFloatWidth spec true (floatSign spec negative) "" text
  | .B754_nan negative _ _ =>
      let text := if spec.conversion = 'E' || spec.conversion = 'G' then "NAN" else "nan"
      applyFloatWidth spec true (floatSign spec negative) "" text

private def formatSignedInteger (spec : PrintfConversion) (value : Int) : String :=
  let negative := value < 0
  let sign :=
    if negative then "-"
    else if spec.flags.contains '+' then "+"
    else if spec.flags.contains ' ' then " "
    else ""
  applyNumericWidth spec sign "" (conversionDigits spec 10 false value.natAbs)

private def formatUnsignedInteger (spec : PrintfConversion) (value : Nat) : String :=
  let (base, upper) :=
    match spec.conversion with
    | 'o' => (8, false)
    | 'x' => (16, false)
    | 'X' => (16, true)
    | _ => (10, false)
  let digits := conversionDigits spec base upper value
  -- `#` with `o` asks for a first digit zero: nothing is added when the
  -- precision has already put one there, and the zero is written for the
  -- value zero with precision zero. With `x` it adds nothing to the value zero.
  let leader :=
    if !spec.flags.contains '#' then ""
    else match spec.conversion with
      | 'o' => if digits.startsWith "0" then "" else "0"
      | 'x' => if value = 0 then "" else "0x"
      | 'X' => if value = 0 then "" else "0X"
      | _ => ""
  applyNumericWidth spec "" leader digits

private def int32Length (length : String) : Bool :=
  ["", "h", "hh", "l", "z", "t"].contains length

private def int64Length (length : String) : Bool :=
  ["ll", "j"].contains length

/-- Format one `printf` argument.  The order of the length/argument checks
    mirrors `Interp.ml`'s pattern match, including its two historically
    unterminated diagnostic strings. -/
def format_printf_value (maxStringBytes : Nat) (m : Mem)
    (spec : PrintfConversion) (arg : Val) : String :=
  match spec.conversion with
  | 'd' | 'i' =>
      if int32Length spec.length then
        match arg with
        | .Vint value => formatSignedInteger spec (I32.signed value)
        | _ => "<int argument expected>"
      else if int64Length spec.length then
        match arg with
        | .Vlong value => formatSignedInteger spec (I64.signed value)
        | _ => "<long long argument expected"
      else
        "<unrecognized format>"
  | 'u' | 'o' | 'x' | 'X' =>
      if int32Length spec.length then
        match arg with
        | .Vint value => formatUnsignedInteger spec value.toNat
        | _ => "<int argument expected>"
      else if int64Length spec.length then
        match arg with
        | .Vlong value => formatUnsignedInteger spec value.toNat
        | _ => "<long long argument expected"
      else
        "<unrecognized format>"
  | 'c' =>
      if int32Length spec.length then
        match arg with
        | .Vint value =>
            applyTextWidth spec (String.ofList [Char.ofNat (value.toNat % 256)])
        | _ => "<int argument expected>"
      else
        "<unrecognized format>"
  | 's' =>
      if spec.length.isEmpty then
        match arg with
        | .Vptr blk ofs =>
            match extract_string maxStringBytes m blk ofs with
            | none => "<bad string>"
            | some text => text
        | _ => "<pointer argument expected>"
      else
        "<unrecognized format>"
  | 'p' =>
      if spec.length.isEmpty then
        match arg with
        | .Vptr blk ofs =>
            "<" ++ toString (Pos.toNat blk) ++ signedWithPlus (I64.signed ofs) ++ ">"
        | .Vint value => formatUnsignedInteger { spec with conversion := 'x' } value.toNat
        | _ => "<int or pointer argument expected>"
      else
        "<unrecognized format>"
  | 'f' | 'e' | 'E' | 'g' | 'G' | 'a' =>
      match arg with
      | .Vfloat value =>
          if spec.length.isEmpty || spec.length = "l" then
            formatFloat spec value
          else
            "<unrecognized format>"
      | _ =>
          if spec.length.isEmpty then "<float argument expected"
          else "<unrecognized format>"
  | _ => "<unrecognized format>"

/-- Pure `Interp.ml` `do_printf`: scan a format string, consume arguments,
    and return the bytes that the eventual IO boundary should emit. -/
def do_printf (maxStringBytes : Nat) (m : Mem) (format : String)
    (args : List Val) : String :=
  let rec scan : Nat → List Char → List Val → List String → String
    | 0, remaining, _, pieces =>
        String.intercalate "" (pieces.reverse) ++ String.ofList remaining
    | _ + 1, [], _, pieces => String.intercalate "" pieces.reverse
    | fuel + 1, '%' :: rest, values, pieces =>
        match parse_printf_conversion rest with
        | none => scan fuel rest values ("%" :: pieces)
        | some (spec, rest') =>
            if spec.conversion = '%' then
              scan fuel rest' values ("%" :: pieces)
            else match values with
              | [] => scan fuel rest' [] ("<missing argument>" :: pieces)
              | value :: values' =>
                  scan fuel rest' values'
                    (format_printf_value maxStringBytes m spec value :: pieces)
    | fuel + 1, c :: rest, values, pieces =>
        scan fuel rest values (String.ofList [c] :: pieces)
  scan (format.toList.length + 1) format.toList args []

/-! ## External-argument conversion -/

private def convert_external_arg_with {Ty : Type}
    (invertSymbol : Block → Option Ident) (v : Val) (_ty : Ty) :
    Option Eventval :=
  match v with
  | .Vint i => some (.EVint i)
  | .Vfloat f => some (.EVfloat f)
  | .Vsingle f => some (.EVsingle f)
  | .Vlong n => some (.EVlong n)
  | .Vptr b ofs =>
      (invertSymbol b).map (fun id => .EVptr_global id ofs)
  | .Vundef => none

/-- Convert one C value through the symbol-only environment supplied to a
    `Cexec.ExternalRunner`.  As in `Interp.ml`, the C type is intentionally
    ignored: this adapter accepts pointers to static globals as well as the
    public globals accepted by the semantic event converter. -/
def convert_external_arg_senv {Ty : Type} (ge : Senv.T) (v : Val) (ty : Ty) :
    Option Eventval :=
  convert_external_arg_with ge.invert_symbol v ty

def convert_external_args_senv {Ty : Type} (ge : Senv.T) :
    List Val → List Ty → Option (List Eventval)
  | [], [] => some []
  | v :: vs, ty :: tys => do
      let ev ← convert_external_arg_senv ge v ty
      let evs ← convert_external_args_senv ge vs tys
      some (ev :: evs)
  | _, _ => none

/-! ## Source-interpreter external functions -/

/-- A pure external-call result keeps the text emitted by `printf` alongside
    the semantic tuple consumed by `Cexec.ExternalRunner`. -/
structure ExternalCallResult : Type where
  output : String
  world : World
  trace : Trace
  value : Val
  memory : Mem

/-- One attempted callback invocation.  OCaml emits `printf` output before it
    converts the call arguments to an observable event, so `output` can be
    nonempty even when `result` is `none` and execution becomes stuck. -/
structure ExternalCallAttempt : Type where
  output : String
  result : Option ExternalCallResult

/-- An external runner that keeps non-semantic output as explicit data.

    `Cexec.ExternalRunner` deliberately returns only the semantic result.
    Keeping this richer callback at the interpreter boundary lets a driver
    capture `printf` bytes without a mutable formatter or an IO effect hidden
    inside executable semantics. -/
abbrev CapturingExternalRunner := String → Signature → Senv.T → World →
  List Val → Mem → ExternalCallAttempt

/-- Forget only the captured output when entering `Cexec`. -/
def semanticExternalRunner (external : CapturingExternalRunner) :
    Cexec.ExternalRunner :=
  fun id sg ge w args m => do
    let result ← (external id sg ge w args m).result
    some (result.world, result.trace, result.value, result.memory)

/-- C `printf` returns the number of bytes emitted.  Each character of the
    formatted output stands for one byte (its code is below 256), as in
    OCaml's strings, so the number of bytes is the number of characters. -/
private def printfReturnValue (output : String) : Int32 :=
  I32.repr (output.length : Int)

/-- Output-preserving implementation of `Interp.ml`'s callback, including
    the source ordering where formatted bytes precede event conversion. -/
def emulate_external_attempt (maxStringBytes : Nat) (id : String)
    (sg : Signature) (ge : Senv.T) (w : World) (args : List Val) (m : Mem) :
    ExternalCallAttempt :=
  match id, args with
  | "printf", .Vptr blk ofs :: rest =>
      match extract_string maxStringBytes m blk ofs with
      | none => { output := "", result := none }
      | some format =>
          let output := do_printf maxStringBytes m format rest
          let value := printfReturnValue output
          match convert_external_args_senv ge args sg.sig_args with
          | none => { output := output, result := none }
          | some eventArgs =>
              { output := output
                result := some
                  { output := output
                    world := w
                    trace := [.Event_syscall id eventArgs (.EVint value)]
                    value := .Vint value
                    memory := m } }
  | _, _ => { output := "", result := none }

/-- Pure implementation of `Interp.ml`'s `do_external_function`.

    Only `printf` is intercepted, exactly as in the source interpreter.  The
    returned `output` is for the IO driver; `trace`, `value`, and `memory`
    provide the executable semantic result. -/
def emulate_external_function (maxStringBytes : Nat) (id : String)
    (sg : Signature) (ge : Senv.T) (w : World) (args : List Val) (m : Mem) :
    Option ExternalCallResult :=
  (emulate_external_attempt maxStringBytes id sg ge w args m).result

/-- Semantic projection of `emulate_external_function`, ready to pass to
    `Cexec.do_step`.  An IO-level interpreter should call the pure emulator
    when it also needs to emit `ExternalCallResult.output`. -/
def do_external_function (maxStringBytes : Nat) : Cexec.ExternalRunner :=
  semanticExternalRunner (emulate_external_attempt maxStringBytes)

/-- CompCert's source interpreter does not emulate inline assembly. -/
def do_inline_assembly : Cexec.ExternalRunner :=
  fun _ _ _ _ _ _ => none

/-- Full-global-environment convenience wrapper retained for callers that
    prepare execution through `Csem.genv`. -/
def convert_external_arg (ge : Csem.genv) (v : Val) (ty : Ctypes.type) :
    Option Eventval :=
  convert_external_arg_senv (Genv.to_senv ge.genv_genv) v ty

def convert_external_args (ge : Csem.genv) :
    List Val → List Ctypes.type → Option (List Eventval)
  | [], [] => some []
  | v :: vs, ty :: tys => do
      let ev ← convert_external_arg ge v ty
      let evs ← convert_external_args ge vs tys
      some (ev :: evs)
  | _, _ => none

/-! ## Program/world preparation -/

/-- The interpreter world program preserves functions, makes volatile globals
    writable, and clears initialization of all other globals. -/
def world_program (prog : Csyntax.program) : Csyntax.program :=
  let changeDef : Ident × Globdef (Csyntax.fundef) Ctypes.type →
      Ident × Globdef (Csyntax.fundef) Ctypes.type
    | (id, .Gvar gv) =>
        let gv' :=
          if gv.gvar_volatile then
            { gv with gvar_readonly := false, gvar_volatile := false }
          else
            { gv with gvar_init := [] }
        (id, .Gvar gv')
    | (id, .Gfun fd) => (id, .Gfun fd)
  { prog with prog_defs := prog.prog_defs.map changeDef }

/-- Add a generated internal `%main%` function under an explicitly supplied
    atom.  Atom allocation is kept outside this pure transformation. -/
def change_main_function (prog : Csyntax.program) (newMainId : Ident)
    (newMainFn : Csyntax.function) : Csyntax.program :=
  { prog with
    prog_main := newMainId
    prog_defs := (newMainId, .Gfun (.Internal newMainFn)) :: prog.prog_defs }

def call_main3_function (mainId : Ident) (mainTy : Ctypes.type) : Csyntax.function :=
  let mainVar := .Evalof (.Evar mainId mainTy) mainTy
  let arg := .Eval (.Vint (I32.repr 0)) type_int32s
  { fn_return := type_int32s
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_body := .Sreturn (some (.Ecall mainVar
      (.Econs arg (.Econs arg .Enil)) type_int32s)) }

def call_other_main_function (mainId : Ident) (mainTy mainTyRes : Ctypes.type) :
    Csyntax.function :=
  let mainVar := .Evalof (.Evar mainId mainTy) mainTy
  { fn_return := type_int32s
    fn_callconv := cc_default
    fn_params := []
    fn_vars := []
    fn_body := .Ssequence
      (.Sdo (.Ecall mainVar .Enil mainTyRes))
      (.Sreturn (some (.Eval (.Vint (I32.repr 0)) type_int32s))) }

def find_main_function (name : Ident) :
    List (Ident × Globdef Csyntax.fundef Ctypes.type) → Option Csyntax.fundef
  | [] => none
  | (id, .Gfun fd) :: defs => if id = name then some fd else find_main_function name defs
  | (_, .Gvar _) :: defs => find_main_function name defs

/-- Adapt the source program's entry point to Csem's required `int main(void)`.
    `none` represents the source diagnostic cases (missing or wrong entry type). -/
def fixup_main (prog : Csyntax.program) (generatedMainId : Ident) :
    Option Csyntax.program :=
  match find_main_function prog.prog_main prog.prog_defs with
  | none => none
  | some mainFd =>
      let mainTy := Csyntax.type_of_fundef mainFd
      if mainTy = .Tfunction [] type_int32s cc_default then
        some prog
      else
        match mainTy with
        | .Tfunction [ .Tint _ _ _,
            .Tpointer (.Tpointer (.Tint .I8 _ _) _) _ ] (.Tint _ _ _) _ =>
            some (change_main_function prog generatedMainId
              (call_main3_function prog.prog_main mainTy))
        | .Tfunction [] tyRes _ =>
            some (change_main_function prog generatedMainId
              (call_other_main_function prog.prog_main mainTy tyRes))
        | _ => none

/-! ## Stuck-expression diagnostics -/

private def hasStuckReduction {A : Type} : Cexec.reducts A → Bool
  | [] => false
  | (_, .Stuckred) :: _ => true
  | _ :: rest => hasStuckReduction rest

mutual
  private def diagnosticExprFuel : Csyntax.expr → Nat
    | .Eval .. | .Evar .. | .Esizeof .. | .Ealignof .. | .Eloc .. => 1
    | .Efield expression _ _ | .Evalof expression _ | .Ederef expression _
    | .Eaddrof expression _ | .Eunop _ expression _ | .Ecast expression _
    | .Epostincr _ expression _ | .Eparen expression _ _ =>
        diagnosticExprFuel expression + 1
    | .Ebinop _ left right _ | .Eseqand left right _ | .Eseqor left right _
    | .Eassign left right _ | .Eassignop _ left right _ _
    | .Ecomma left right _ =>
        max (diagnosticExprFuel left) (diagnosticExprFuel right) + 1
    | .Econdition condition ifTrue ifFalse _ =>
        max (diagnosticExprFuel condition)
          (max (diagnosticExprFuel ifTrue) (diagnosticExprFuel ifFalse)) + 1
    | .Ecall function args _ =>
        max (diagnosticExprFuel function) (diagnosticListFuel args) + 1
    | .Ebuiltin _ _ args _ => diagnosticListFuel args + 1

  private def diagnosticListFuel : Csyntax.exprlist → Nat
    | .Enil => 1
    | .Econs first rest =>
        max (diagnosticExprFuel first) (diagnosticListFuel rest) + 1
end

mutual
  /-- Collect the innermost stuck subexpressions using the same strict
      recursive cases as `Interp.ml`'s `diagnose_stuck_expr`. -/
  private def diagnoseStuckExprAux (ge : Csem.genv)
      (external inlineAsm : Cexec.ExternalRunner) (w : World)
      (e : Csem.env) (m : Mem) : Nat → Csem.kind →
      Csyntax.expr → List Csyntax.expr
    | 0, _, _ => []
    | fuel + 1, evaluationKind, expression =>
        let nested :=
          match evaluationKind, expression with
          | .LV, .Ederef operand _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV operand
          | .LV, .Efield operand _ _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV operand
          | .RV, .Evalof operand _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .LV operand
          | .RV, .Eaddrof operand _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .LV operand
          | .RV, .Eunop _ operand _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV operand
          | .RV, .Ebinop _ left right _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV left ++
                diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV right
          | .RV, .Ecast operand _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV operand
          | .RV, .Econdition condition _ _ _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV condition
          | .RV, .Eassign left right _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .LV left ++
                diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV right
          | .RV, .Eassignop _ left right _ _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .LV left ++
                diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV right
          | .RV, .Epostincr _ operand _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .LV operand
          | .RV, .Ecomma first _ _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV first
          | .RV, .Eparen operand _ _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV operand
          | .RV, .Ecall function args _ =>
              diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV function ++
                diagnoseStuckListAux ge external inlineAsm w e m fuel args
          | .RV, .Ebuiltin _ _ args _ =>
              diagnoseStuckListAux ge external inlineAsm w e m fuel args
          | _, _ => []
        if nested.isEmpty then
          if hasStuckReduction
              (Cexec.step_expr ge external inlineAsm e w evaluationKind expression m) then
            [expression]
          else
            []
        else
          nested

  /-- Strict argument-list half of `diagnoseStuckExprAux`. -/
  private def diagnoseStuckListAux (ge : Csem.genv)
      (external inlineAsm : Cexec.ExternalRunner) (w : World)
      (e : Csem.env) (m : Mem) : Nat → Csyntax.exprlist → List Csyntax.expr
    | 0, _ => []
    | _ + 1, .Enil => []
    | fuel + 1, .Econs first rest =>
        diagnoseStuckExprAux ge external inlineAsm w e m fuel .RV first ++
          diagnoseStuckListAux ge external inlineAsm w e m fuel rest
end

/-- Pure diagnostic counterpart of `Interp.ml`'s formatter-mutating helper.
    Every returned expression is one the source interpreter would print as a
    stuck subexpression; the list fixes a deterministic syntactic order. -/
def diagnose_stuck_expr (ge : Csem.genv)
    (external inlineAsm : Cexec.ExternalRunner) (w : World)
    (_function : Csyntax.function) (expression : Csyntax.expr)
    (_continuation : Csem.cont) (e : Csem.env) (m : Mem) :
    List Csyntax.expr :=
  diagnoseStuckExprAux ge external inlineAsm w e m (diagnosticExprFuel expression)
    .RV expression

/-- Diagnose a stuck expression state; other state forms have no
    subexpression diagnostic in the OCaml interpreter. -/
def diagnose_stuck_state (ge : Csem.genv)
    (external inlineAsm : Cexec.ExternalRunner) (w : World) :
    Csem.state → List Csyntax.expr
  | .ExprState function expression continuation e m =>
      diagnose_stuck_expr ge external inlineAsm w function expression continuation e m
  | _ => []

/-! ## Verified executable stepping, without process exits -/

structure Successor : Type where
  rule : String
  trace : Trace
  state : Csem.state
  world : World

inductive StepResult : Type where
  | terminated (code : Int32)
  | stuck
  | successors (steps : List Successor)

private def hasStuck : List Cexec.transition → Bool
  | [] => false
  | .TR _ _ .Stuckstate :: _ => true
  | _ :: rest => hasStuck rest

private def transitionSuccessor (w : World) : Cexec.transition → Option Successor
  | .TR rule trace state => do
      let w' ← do_events w trace
      some { rule := rule, trace := trace, state := state, world := w' }

/-- Execute exactly one interpreter step.  Unlike the OCaml source this never
    calls `exit`; termination, undefined behavior, and successors are data. -/
def do_step (ge : Csem.genv) (external inlineAsm : Cexec.ExternalRunner)
    (w : World) (s : Csem.state) : StepResult :=
  match Cexec.at_final_state s with
  | some code => .terminated code
  | none =>
      let transitions := Cexec.do_step ge external inlineAsm w s
      if transitions.isEmpty || hasStuck transitions then
        .stuck
      else
        match transitions.mapM (transitionSuccessor w) with
        | some steps => .successors steps
        | none => .stuck

def choose (mode : Mode) (index : Nat) (steps : List Successor) : Option Successor :=
  match mode, steps with
  | _, [] => none
  | .First, step :: _ => some step
  | .Random, _ => steps[index % steps.length]?
  | .All, _ => none

@[simp] theorem choose_first_cons (index : Nat) (step : Successor)
    (steps : List Successor) :
    choose .First index (step :: steps) = some step := rfl

theorem choose_random_cons_isSome (index : Nat) (step : Successor)
    (steps : List Successor) :
    (choose .Random index (step :: steps)).isSome = true := by
  unfold choose
  have hlt : index % (step :: steps).length < (step :: steps).length :=
    Nat.mod_lt index (by simp)
  rw [List.getElem?_eq_getElem hlt]
  rfl

/-! ## Bounded single-execution exploration -/

/-- Pure effects required by the single-path execution loop.  An IO caller
    can obtain entropy before invoking the loop and expose it through
    `randomIndex`; no random generator, formatter, or mutable output buffer is
    hidden in the semantics.  The callback's second argument is always the
    positive number of available successors. -/
structure ExecutionCallbacks : Type where
  external : CapturingExternalRunner
  inlineAsm : Cexec.ExternalRunner
  randomIndex : Nat → Nat → Nat

/-- Source-interpreter callbacks.  The supplied random callback is consulted
    only in `Mode.Random`; `Mode.First` remains deterministic. -/
def sourceExecutionCallbacks (maxStringBytes : Nat)
    (randomIndex : Nat → Nat → Nat) : ExecutionCallbacks :=
  { external := emulate_external_attempt maxStringBytes
    inlineAsm := do_inline_assembly
    randomIndex := randomIndex }

inductive ExecutionStatus : Type where
  | terminated (code : Int32)
  | stuck
  | fuelExhausted
  | unsupportedAllMode
  | selectionFailed
  deriving DecidableEq, Repr

/-- One selected source transition and all of its driver-visible effects. -/
structure ExecutionStep : Type where
  time : Nat
  choice : Nat
  rule : String
  trace : Trace
  state : Csem.state
  world : World
  output : String

/-- Location of one item in the source interpreter's presentation order.
    Single-path execution uses `stateId := none`; `All` uses the source-level
    state number displayed as `time.stateId`. -/
structure PresentationPoint : Type where
  time : Nat
  stateId : Option Nat

/-- Ordered, renderer-independent effects produced by the interpreter driver.

    Callback bytes are explicit even on a final stuck step.  Observable events
    are individual trace elements in the order in which `do_events` visits
    them.  Keeping states and stopping reports as data lets the IO adapter
    apply trace-level filtering without rerunning semantics. -/
inductive PresentationEvent : Type where
  | state (point : PresentationPoint) (state : Csem.state) (world : World)
  | callback (point : PresentationPoint) (output : String)
  | observable (point : PresentationPoint) (event : Event)
  | selectedTransition (point : PresentationPoint) (choice : Nat) (rule : String)
  | allTransition (point : PresentationPoint) (rule : String) (targetId : Nat)
  | terminated (point : PresentationPoint) (code : Int32)
  | stuck (point : PresentationPoint) (state : Csem.state) (world : World)
      (stuckExpressions : List Csyntax.expr)

/-- Result of a bounded `First` or `Random` execution.

    `state` and `world` are the exact stopping configuration; `steps` keeps
    transition rules, traces, successor states, and post-event worlds in
    chronological order.  `capturedOutput` concatenates callback output in
    source order, including `printf` bytes emitted before an eventual stuck
    result. -/
structure ExecutionReport : Type where
  status : ExecutionStatus
  time : Nat
  state : Csem.state
  world : World
  steps : List ExecutionStep
  capturedOutput : String
  stuckExpressions : List Csyntax.expr

/-- A compatibility `ExecutionReport` paired with exact source-ordered data
    for the IO presentation layer. -/
structure OrderedExecutionReport : Type where
  report : ExecutionReport
  presentation : List PresentationEvent

private def finishExecution (status : ExecutionStatus) (time : Nat)
    (state : Csem.state) (w : World) (stepsRev : List ExecutionStep)
    (outputRev : List String) (stuckExpressions : List Csyntax.expr := []) :
    ExecutionReport :=
  { status := status
    time := time
    state := state
    world := w
    steps := stepsRev.reverse
    capturedOutput := String.intercalate "" outputRev.reverse
    stuckExpressions := stuckExpressions }

private def presentationPoint (time : Nat) (stateId : Option Nat := none) :
    PresentationPoint :=
  { time := time, stateId := stateId }

private def addCallbackPresentationRev (point : PresentationPoint)
    (output : String) (eventsRev : List PresentationEvent) :
    List PresentationEvent :=
  if output.isEmpty then eventsRev else .callback point output :: eventsRev

private def addTracePresentationRev (point : PresentationPoint) (trace : Trace)
    (eventsRev : List PresentationEvent) : List PresentationEvent :=
  trace.foldl (fun eventsRev event => .observable point event :: eventsRev) eventsRev

private def addSuccessorTracePresentationRev (point : PresentationPoint)
    (successors : List Successor) (eventsRev : List PresentationEvent) :
    List PresentationEvent :=
  successors.foldl
    (fun eventsRev successor =>
      addTracePresentationRev point successor.trace eventsRev)
    eventsRev

/-- Run the capturing callback exactly when `Cexec.do_external` delegates to
    it.  Built-ins handled by CompCert itself and all other external-function
    forms have no callback-owned output. -/
private def capturedExternalAttempt (external : CapturingExternalRunner)
    (ge : Csem.genv) (w : World) (args : List Val) (m : Mem) :
    ExternalFunction → ExternalCallAttempt
  | .EF_external name signature =>
      external name signature (Genv.to_senv ge.genv_genv) w args m
  | .EF_builtin name signature | .EF_runtime name signature =>
      match lookup_builtin_function name signature with
      | some _ => { output := "", result := none }
      | none => external name signature (Genv.to_senv ge.genv_genv) w args m
  | _ => { output := "", result := none }

/-- A semantic step paired with callback-owned output produced while
    computing it. -/
structure CapturingStepResult : Type where
  step : StepResult
  output : String

mutual
  /-- Capture external builtin redexes in `Cexec.step_expr` evaluation order.
      Callbacks are pure; the semantic step uses their unchanged projections. -/
  private def expressionCallbackOutput (ge : Csem.genv)
      (external : CapturingExternalRunner) (world : World) (memory : Mem) :
      Nat → Csem.kind → Csyntax.expr → String
    | 0, _, _ => ""
    | fuel + 1, kind, expression =>
        match kind, expression with
        | .LV, .Ederef operand _ | .LV, .Efield operand _ _ =>
            expressionCallbackOutput ge external world memory fuel .RV operand
        | .RV, .Evalof operand _ | .RV, .Eaddrof operand _
        | .RV, .Epostincr _ operand _ =>
            expressionCallbackOutput ge external world memory fuel .LV operand
        | .RV, .Eunop _ operand _ | .RV, .Ecast operand _
        | .RV, .Eparen operand _ _ | .RV, .Econdition operand _ _ _
        | .RV, .Eseqand operand _ _ | .RV, .Eseqor operand _ _
        | .RV, .Ecomma operand _ _ =>
            expressionCallbackOutput ge external world memory fuel .RV operand
        | .RV, .Ebinop _ left right _ =>
            expressionCallbackOutput ge external world memory fuel .RV left ++
              expressionCallbackOutput ge external world memory fuel .RV right
        | .RV, .Eassign left right _ | .RV, .Eassignop _ left right _ _ =>
            expressionCallbackOutput ge external world memory fuel .LV left ++
              expressionCallbackOutput ge external world memory fuel .RV right
        | .RV, .Ecall function arguments _ =>
            expressionCallbackOutput ge external world memory fuel .RV function ++
              argumentCallbackOutput ge external world memory fuel arguments
        | .RV, .Ebuiltin externalFunction argumentTypes arguments _ =>
            match Cexec.is_val_list arguments with
            | none => argumentCallbackOutput ge external world memory fuel arguments
            | some values =>
                match Cexec.sem_cast_arguments values argumentTypes memory with
                | none => ""
                | some arguments =>
                    (capturedExternalAttempt external ge world arguments memory
                      externalFunction).output
        | _, _ => ""

  /-- Argument-list traversal paired with `expressionCallbackOutput`. -/
  private def argumentCallbackOutput (ge : Csem.genv)
      (external : CapturingExternalRunner) (world : World) (memory : Mem) :
      Nat → Csyntax.exprlist → String
    | 0, _ | _ + 1, .Enil => ""
    | fuel + 1, .Econs first rest =>
        expressionCallbackOutput ge external world memory fuel .RV first ++
          argumentCallbackOutput ge external world memory fuel rest
end

/-- Output-preserving `do_step` for the single-execution driver.

    Ordinary C calls to `printf` enter an external `Callstate`.  This wrapper
    evaluates the rich callback once, then gives `Cexec` a pure replay of its
    semantic projection.  Thus a future IO boundary may emit the returned
    bytes exactly once, and output remains available even when the callback's
    semantic result is `none`. -/
def do_step_capturing (ge : Csem.genv) (callbacks : ExecutionCallbacks)
    (w : World) (state : Csem.state) : CapturingStepResult :=
  match state with
  | .Callstate (.External externalFunction _ _ _) args _ m =>
      let attempt :=
        capturedExternalAttempt callbacks.external ge w args m externalFunction
      let replay := semanticExternalRunner (fun _ _ _ _ _ _ => attempt)
      { step := do_step ge replay callbacks.inlineAsm w state
        output := attempt.output }
  | .ExprState _ expression _ _ memory =>
      { step := do_step ge (semanticExternalRunner callbacks.external)
          callbacks.inlineAsm w state
        output := expressionCallbackOutput ge callbacks.external w memory
          (diagnosticExprFuel expression) .RV expression }
  | _ =>
      { step := do_step ge (semanticExternalRunner callbacks.external)
          callbacks.inlineAsm w state
        output := "" }

/-- Fuel-bounded counterpart of `Interp.ml`'s `explore_one`.

    Fuel counts selected transitions.  Terminal and stuck configurations are
    still classified after the last allowed transition.  Random selection is
    normalized modulo the nonempty successor count, matching the range
    guarantee of OCaml's `Random.int`.  `Mode.All` is rejected explicitly;
    use `explore_all_fuel` for the intentionally non-deduplicating frontier
    API below. -/
def explore_one_fuel (fuel : Nat) (mode : Mode) (ge : Csem.genv)
    (callbacks : ExecutionCallbacks) (initialState : Csem.state)
    (initialWorld : World) : ExecutionReport :=
  let external := semanticExternalRunner callbacks.external
  let rec loop : Nat → Nat → Csem.state → World → List ExecutionStep →
      List String → ExecutionReport
    | remaining, time, state, w, stepsRev, outputRev =>
        let captured := do_step_capturing ge callbacks w state
        match captured.step with
        | .terminated code =>
            finishExecution (.terminated code) time state w stepsRev outputRev
        | .stuck =>
            let outputRev :=
              if captured.output.isEmpty then outputRev else captured.output :: outputRev
            finishExecution .stuck time state w stepsRev outputRev
              (diagnose_stuck_state ge external callbacks.inlineAsm w state)
        | .successors successors =>
            match remaining with
            | 0 =>
                finishExecution .fuelExhausted time state w stepsRev outputRev
            | remaining + 1 =>
                let rawIndex :=
                  match mode with
                  | .First => 0
                  | .Random => callbacks.randomIndex time successors.length
                  | .All => 0
                match choose mode rawIndex successors with
                | none =>
                    finishExecution .selectionFailed time state w stepsRev outputRev
                | some successor =>
                    let selectedIndex :=
                      match mode with
                      | .Random => rawIndex % successors.length
                      | _ => 0
                    let executed : ExecutionStep :=
                      { time := time
                        choice := selectedIndex
                        rule := successor.rule
                        trace := successor.trace
                        state := successor.state
                        world := successor.world
                        output := captured.output }
                    loop remaining (time + 1) successor.state successor.world
                      (executed :: stepsRev) (captured.output :: outputRev)
  match mode with
  | .All =>
      finishExecution .unsupportedAllMode 0 initialState initialWorld [] []
  | .First => loop fuel 0 initialState initialWorld [] []
  | .Random => loop fuel 0 initialState initialWorld [] []

/-- Source-ordered counterpart of `explore_one_fuel` for an IO adapter.

    The compatibility report is unchanged.  Presentation starts with each
    pre-step state.  Callback bytes precede all observable events from the
    computed successor list, and the selected-transition marker follows those
    events exactly as in `Interp.ml`.  A stuck callback is retained before the
    stuck report; a successful step rejected by the fuel bound contributes no
    callback bytes because no transition is committed. -/
def explore_one_fuel_ordered (fuel : Nat) (mode : Mode) (ge : Csem.genv)
    (callbacks : ExecutionCallbacks) (initialState : Csem.state)
    (initialWorld : World) : OrderedExecutionReport :=
  let external := semanticExternalRunner callbacks.external
  let finish (status : ExecutionStatus) (time : Nat) (state : Csem.state)
      (w : World) (stepsRev : List ExecutionStep) (outputRev : List String)
      (presentationRev : List PresentationEvent)
      (stuckExpressions : List Csyntax.expr := []) : OrderedExecutionReport :=
    { report := finishExecution status time state w stepsRev outputRev stuckExpressions
      presentation := presentationRev.reverse }
  let rec loop : Nat → Nat → Csem.state → World → List ExecutionStep →
      List String → List PresentationEvent → OrderedExecutionReport
    | remaining, time, state, w, stepsRev, outputRev, presentationRev =>
        let point := presentationPoint time
        let presentationRev := .state point state w :: presentationRev
        let captured := do_step_capturing ge callbacks w state
        match captured.step with
        | .terminated code =>
            finish (.terminated code) time state w stepsRev outputRev
              (.terminated point code :: presentationRev)
        | .stuck =>
            let outputRev :=
              if captured.output.isEmpty then outputRev else captured.output :: outputRev
            let presentationRev :=
              addCallbackPresentationRev point captured.output presentationRev
            let stuckExpressions :=
              diagnose_stuck_state ge external callbacks.inlineAsm w state
            finish .stuck time state w stepsRev outputRev
              (.stuck point state w stuckExpressions :: presentationRev)
              stuckExpressions
        | .successors successors =>
            match remaining with
            | 0 =>
                finish .fuelExhausted time state w stepsRev outputRev presentationRev
            | remaining + 1 =>
                let rawIndex :=
                  match mode with
                  | .First => 0
                  | .Random => callbacks.randomIndex time successors.length
                  | .All => 0
                match choose mode rawIndex successors with
                | none =>
                    finish .selectionFailed time state w stepsRev outputRev presentationRev
                | some successor =>
                    let selectedIndex :=
                      match mode with
                      | .Random => rawIndex % successors.length
                      | _ => 0
                    let executed : ExecutionStep :=
                      { time := time
                        choice := selectedIndex
                        rule := successor.rule
                        trace := successor.trace
                        state := successor.state
                        world := successor.world
                        output := captured.output }
                    let presentationRev :=
                      addCallbackPresentationRev point captured.output presentationRev
                    let presentationRev :=
                      addSuccessorTracePresentationRev point successors presentationRev
                    let presentationRev :=
                      .selectedTransition point selectedIndex successor.rule :: presentationRev
                    loop remaining (time + 1) successor.state successor.world
                      (executed :: stepsRev) (captured.output :: outputRev) presentationRev
  match mode with
  | .All =>
      { report := finishExecution .unsupportedAllMode 0 initialState initialWorld [] []
        presentation := [] }
  | .First => loop fuel 0 initialState initialWorld [] [] []
  | .Random => loop fuel 0 initialState initialWorld [] [] []

@[simp] theorem explore_one_fuel_all_status (fuel : Nat) (ge : Csem.genv)
    (callbacks : ExecutionCallbacks) (state : Csem.state) (w : World) :
    (explore_one_fuel fuel .All ge callbacks state w).status =
      .unsupportedAllMode := rfl

/-! ## Bounded all-successor exploration -/

structure FrontierState : Type where
  id : Nat
  state : Csem.state
  world : World

structure AllTransition : Type where
  sourceId : Nat
  rule : String
  targetId : Nat

structure ExplorationReport : Type where
  transitions : List AllTransition
  terminated : List (Nat × Int32)
  stuck : List Nat
  frontier : List FrontierState

private structure FrontierAdvance : Type where
  next : List FrontierState
  transitions : List AllTransition
  terminated : List (Nat × Int32)
  stuck : List Nat
  nextId : Nat

private def assignSuccessors (sourceId : Nat) :
    Nat → List Successor → Nat × List FrontierState × List AllTransition
  | nextId, [] => (nextId, [], [])
  | nextId, step :: rest =>
      let target : FrontierState :=
        { id := nextId, state := step.state, world := step.world }
      let (nextId', states, transitions) := assignSuccessors sourceId (nextId + 1) rest
      (nextId', target :: states,
        { sourceId := sourceId, rule := step.rule, targetId := target.id } :: transitions)

private def advanceFrontier (ge : Csem.genv) (external inlineAsm : Cexec.ExternalRunner)
    (frontier : List FrontierState) (nextId : Nat) : FrontierAdvance :=
  match frontier with
  | [] => { next := [], transitions := [], terminated := [], stuck := [], nextId := nextId }
  | entry :: rest =>
      let head : FrontierAdvance :=
        match do_step ge external inlineAsm entry.world entry.state with
        | .terminated code =>
            { next := [], transitions := [], terminated := [(entry.id, code)], stuck := [],
              nextId := nextId }
        | .stuck =>
            { next := [], transitions := [], terminated := [], stuck := [entry.id], nextId := nextId }
        | .successors steps =>
            let (nextId', states, transitions) := assignSuccessors entry.id nextId steps
            { next := states, transitions := transitions, terminated := [], stuck := [],
              nextId := nextId' }
      let tail := advanceFrontier ge external inlineAsm rest head.nextId
      { next := head.next ++ tail.next
        transitions := head.transitions ++ tail.transitions
        terminated := head.terminated ++ tail.terminated
        stuck := head.stuck ++ tail.stuck
        nextId := tail.nextId }

private def firstUnusedId : List FrontierState → Nat
  | [] => 0
  | entry :: rest => max (entry.id + 1) (firstUnusedId rest)

/-- Explore every successor for a bounded number of rounds without
    deduplication.

    This is the original compatibility API.  It deliberately gives every
    successor a fresh, globally unused ID.  Comparator-verified, per-level
    deduplication matching `Interp.ml`'s `StateMap` traversal is provided by
    `explore_all_fuel_with` below. -/
def explore_all_fuel (fuel : Nat) (ge : Csem.genv)
    (external inlineAsm : Cexec.ExternalRunner)
    (initial : List FrontierState) : ExplorationReport :=
  let rec loop : Nat → List FrontierState → Nat → ExplorationReport → ExplorationReport
    | 0, frontier, _, report => { report with frontier := frontier }
    | fuel + 1, frontier, nextId, report =>
        let advanced := advanceFrontier ge external inlineAsm frontier nextId
        let report' : ExplorationReport :=
          { transitions := report.transitions ++ advanced.transitions
            terminated := report.terminated ++ advanced.terminated
            stuck := report.stuck ++ advanced.stuck
            frontier := advanced.next }
        if advanced.next.isEmpty then
          { report' with frontier := [] }
        else
          loop fuel advanced.next advanced.nextId report'
  loop fuel initial (firstUnusedId initial)
    { transitions := [], terminated := [], stuck := [], frontier := initial }

/-! ## OCaml runtime state comparison

`Interp.ml` uses OCaml's polymorphic structural comparison for the data parts
of states.  This is deliberately *not* an equality decision procedure for the
Lean representation: in particular, memory permissions are omitted and a
`Kcall` context is observed only by applying it to `some_expr`.  The exact,
proof-carrying `StateComparator` API remains separate below.

The small key language records the extracted OCaml representation.  OCaml
orders immediate constructors before heap blocks, assigns separate constructor
tags within those two classes, and compares block fields lexicographically.
Strings retain their primitive lexicographic comparison. -/

private inductive OcamlRuntimeValue : Type where
  | immediate (tag : Nat)
  | block (tag : Nat) (fields : List OcamlRuntimeValue)
  | text (value : String)
  deriving Ord

private def ocamlImmediate (tag : Nat) : OcamlRuntimeValue :=
  .immediate tag

private def ocamlBlock (tag : Nat)
    (fields : List OcamlRuntimeValue) : OcamlRuntimeValue :=
  .block tag fields

private def ocamlRecord (fields : List OcamlRuntimeValue) : OcamlRuntimeValue :=
  ocamlBlock 0 fields

private def ocamlBoolKey : Bool → OcamlRuntimeValue
  | false => ocamlImmediate 0
  | true => ocamlImmediate 1

/-- Extracted Coq `nat` is unary (`O | S`), so its structural order is the
    ordinary natural-number order. -/
private def ocamlNatKey : Nat → OcamlRuntimeValue
  | 0 => ocamlImmediate 0
  | n + 1 => ocamlBlock 0 [ocamlNatKey n]

/-- Runtime shape of extracted Coq `positive`: `xH` is the sole immediate;
    block tag 0 is `xI` and block tag 1 is `xO`.  This intentionally differs
    from the declaration order of Lean's `Pos`. -/
private def ocamlPosKey : Pos → OcamlRuntimeValue
  | .xH => ocamlImmediate 0
  | .xI p => ocamlBlock 0 [ocamlPosKey p]
  | .xO p => ocamlBlock 1 [ocamlPosKey p]

/-- Runtime shape of extracted Coq `N`, used by `attr_alignas`. -/
private def ocamlNKey : Nat → OcamlRuntimeValue
  | 0 => ocamlImmediate 0
  | n + 1 => ocamlBlock 0 [ocamlPosKey (Pos.ofNat2 (n + 1))]

/-- Runtime shape of extracted Coq `Z`, rather than Lean's numeric `Int`
    ordering. -/
private def ocamlIntKey : Int → OcamlRuntimeValue
  | .ofNat 0 => ocamlImmediate 0
  | .ofNat (n + 1) => ocamlBlock 0 [ocamlPosKey (Pos.ofNat2 (n + 1))]
  | .negSucc n => ocamlBlock 1 [ocamlPosKey (Pos.ofNat2 (n + 1))]

/-- CompCert machine integers extract to their canonical unsigned Coq `Z`.
    Their polymorphic structural order is therefore `Z0 | Zpos positive`, not
    unsigned numeric order. -/
private def ocamlWordKey {width : Nat} (word : BitVec width) :
    OcamlRuntimeValue :=
  ocamlNKey word.toNat

private def ocamlOptionKey (key : A → OcamlRuntimeValue) :
    Option A → OcamlRuntimeValue
  | none => ocamlImmediate 0
  | some value => ocamlBlock 0 [key value]

private def ocamlListKey (key : A → OcamlRuntimeValue) :
    List A → OcamlRuntimeValue
  | [] => ocamlImmediate 0
  | value :: rest => ocamlBlock 0 [key value, ocamlListKey key rest]

private def ocamlPairKey (leftKey : A → OcamlRuntimeValue)
    (rightKey : B → OcamlRuntimeValue) (pair : A × B) : OcamlRuntimeValue :=
  ocamlRecord [leftKey pair.1, rightKey pair.2]

private def ocamlTypKey : Typ → OcamlRuntimeValue
  | .Tint => ocamlImmediate 0
  | .Tfloat => ocamlImmediate 1
  | .Tlong => ocamlImmediate 2
  | .Tsingle => ocamlImmediate 3
  | .Tany32 => ocamlImmediate 4
  | .Tany64 => ocamlImmediate 5

private def ocamlXtypeKey : Xtype → OcamlRuntimeValue
  | .Xbool => ocamlImmediate 0
  | .Xint8signed => ocamlImmediate 1
  | .Xint8unsigned => ocamlImmediate 2
  | .Xint16signed => ocamlImmediate 3
  | .Xint16unsigned => ocamlImmediate 4
  | .Xint => ocamlImmediate 5
  | .Xfloat => ocamlImmediate 6
  | .Xlong => ocamlImmediate 7
  | .Xsingle => ocamlImmediate 8
  | .Xptr => ocamlImmediate 9
  | .Xany32 => ocamlImmediate 10
  | .Xany64 => ocamlImmediate 11
  | .Xvoid => ocamlImmediate 12

private def ocamlCallingConventionKey
    (cc : CallingConvention) : OcamlRuntimeValue :=
  ocamlRecord
    [ocamlOptionKey ocamlIntKey cc.cc_vararg,
     ocamlBoolKey cc.cc_unproto,
     ocamlBoolKey cc.cc_structret]

private def ocamlSignatureKey (signature : Signature) : OcamlRuntimeValue :=
  ocamlRecord
    [ocamlListKey ocamlXtypeKey signature.sig_args,
     ocamlXtypeKey signature.sig_res,
     ocamlCallingConventionKey signature.sig_cc]

private def ocamlMemoryChunkKey : MemoryChunk → OcamlRuntimeValue
  | .Mbool => ocamlImmediate 0
  | .Mint8signed => ocamlImmediate 1
  | .Mint8unsigned => ocamlImmediate 2
  | .Mint16signed => ocamlImmediate 3
  | .Mint16unsigned => ocamlImmediate 4
  | .Mint32 => ocamlImmediate 5
  | .Mint64 => ocamlImmediate 6
  | .Mfloat32 => ocamlImmediate 7
  | .Mfloat64 => ocamlImmediate 8
  | .Many32 => ocamlImmediate 9
  | .Many64 => ocamlImmediate 10

private def ocamlExternalFunctionKey : ExternalFunction → OcamlRuntimeValue
  | .EF_external name signature =>
      ocamlBlock 0 [.text name, ocamlSignatureKey signature]
  | .EF_builtin name signature =>
      ocamlBlock 1 [.text name, ocamlSignatureKey signature]
  | .EF_runtime name signature =>
      ocamlBlock 2 [.text name, ocamlSignatureKey signature]
  | .EF_vload chunk => ocamlBlock 3 [ocamlMemoryChunkKey chunk]
  | .EF_vstore chunk => ocamlBlock 4 [ocamlMemoryChunkKey chunk]
  | .EF_malloc => ocamlImmediate 0
  | .EF_free => ocamlImmediate 1
  | .EF_memcpy size align =>
      ocamlBlock 5 [ocamlIntKey size, ocamlIntKey align]
  | .EF_annot kind text args =>
      ocamlBlock 6
        [ocamlPosKey kind, .text text, ocamlListKey ocamlTypKey args]
  | .EF_annot_val kind text arg =>
      ocamlBlock 7 [ocamlPosKey kind, .text text, ocamlTypKey arg]
  | .EF_inline_asm text signature clobbers =>
      ocamlBlock 8
        [.text text, ocamlSignatureKey signature,
         ocamlListKey OcamlRuntimeValue.text clobbers]
  | .EF_debug kind text args =>
      ocamlBlock 9
        [ocamlPosKey kind, ocamlPosKey text, ocamlListKey ocamlTypKey args]

private def ocamlSignednessKey : Ctypes.signedness → OcamlRuntimeValue
  | .Signed => ocamlImmediate 0
  | .Unsigned => ocamlImmediate 1

private def ocamlIntsizeKey : Ctypes.intsize → OcamlRuntimeValue
  | .I8 => ocamlImmediate 0
  | .I16 => ocamlImmediate 1
  | .I32 => ocamlImmediate 2
  | .IBool => ocamlImmediate 3

private def ocamlFloatsizeKey : Ctypes.floatsize → OcamlRuntimeValue
  | .F32 => ocamlImmediate 0
  | .F64 => ocamlImmediate 1

private def ocamlAttrKey (attr : Ctypes.attr) : OcamlRuntimeValue :=
  ocamlRecord
    [ocamlBoolKey attr.attr_volatile,
     ocamlOptionKey ocamlNKey attr.attr_alignas]

mutual
  private def ocamlTypeKey : Ctypes.type → OcamlRuntimeValue
    | .Tvoid => ocamlImmediate 0
    | .Tint size signed attr =>
        ocamlBlock 0
          [ocamlIntsizeKey size, ocamlSignednessKey signed, ocamlAttrKey attr]
    | .Tlong signed attr =>
        ocamlBlock 1 [ocamlSignednessKey signed, ocamlAttrKey attr]
    | .Tfloat size attr =>
        ocamlBlock 2 [ocamlFloatsizeKey size, ocamlAttrKey attr]
    | .Tpointer element attr =>
        ocamlBlock 3 [ocamlTypeKey element, ocamlAttrKey attr]
    | .Tarray element size attr =>
        ocamlBlock 4
          [ocamlTypeKey element, ocamlIntKey size, ocamlAttrKey attr]
    | .Tfunction args result cc =>
        ocamlBlock 5
          [ocamlTypeListKey args, ocamlTypeKey result,
           ocamlCallingConventionKey cc]
    | .Tstruct id attr =>
        ocamlBlock 6 [ocamlPosKey id, ocamlAttrKey attr]
    | .Tunion id attr =>
        ocamlBlock 7 [ocamlPosKey id, ocamlAttrKey attr]
  termination_by type => sizeOf type

  private def ocamlTypeListKey : List Ctypes.type → OcamlRuntimeValue
    | [] => ocamlImmediate 0
    | type :: rest =>
        ocamlBlock 0 [ocamlTypeKey type, ocamlTypeListKey rest]
  termination_by types => sizeOf types
end

private def ocamlBitfieldKey : Ctypes.bitfield → OcamlRuntimeValue
  | .Full => ocamlImmediate 0
  | .Bits size signed position width =>
      ocamlBlock 0
        [ocamlIntsizeKey size, ocamlSignednessKey signed,
         ocamlIntKey position, ocamlIntKey width]

private def ocamlUnaryOperationKey : Cop.unary_operation → OcamlRuntimeValue
  | .Onotbool => ocamlImmediate 0
  | .Onotint => ocamlImmediate 1
  | .Oneg => ocamlImmediate 2
  | .Oabsfloat => ocamlImmediate 3

private def ocamlBinaryOperationKey : Cop.binary_operation → OcamlRuntimeValue
  | .Oadd => ocamlImmediate 0
  | .Osub => ocamlImmediate 1
  | .Omul => ocamlImmediate 2
  | .Odiv => ocamlImmediate 3
  | .Omod => ocamlImmediate 4
  | .Oand => ocamlImmediate 5
  | .Oor => ocamlImmediate 6
  | .Oxor => ocamlImmediate 7
  | .Oshl => ocamlImmediate 8
  | .Oshr => ocamlImmediate 9
  | .Oeq => ocamlImmediate 10
  | .One => ocamlImmediate 11
  | .Olt => ocamlImmediate 12
  | .Ogt => ocamlImmediate 13
  | .Ole => ocamlImmediate 14
  | .Oge => ocamlImmediate 15

private def ocamlIncrOrDecrKey : Cop.incr_or_decr → OcamlRuntimeValue
  | .Incr => ocamlImmediate 0
  | .Decr => ocamlImmediate 1

private def ocamlFloatKey {precision exponent : Nat} :
    Flocq.BinaryFloat precision exponent → OcamlRuntimeValue
  | .B754_zero sign => ocamlBlock 0 [ocamlBoolKey sign]
  | .B754_infinity sign => ocamlBlock 1 [ocamlBoolKey sign]
  | .B754_nan sign payload _ =>
      ocamlBlock 2 [ocamlBoolKey sign, ocamlPosKey payload]
  | .B754_finite sign mantissa exponent _ =>
      ocamlBlock 3
        [ocamlBoolKey sign, ocamlPosKey mantissa, ocamlIntKey exponent]

private def ocamlValKey : Val → OcamlRuntimeValue
  | .Vundef => ocamlImmediate 0
  | .Vint value => ocamlBlock 0 [ocamlWordKey value]
  | .Vlong value => ocamlBlock 1 [ocamlWordKey value]
  | .Vfloat value => ocamlBlock 2 [ocamlFloatKey value]
  | .Vsingle value => ocamlBlock 3 [ocamlFloatKey value]
  | .Vptr block offset =>
      ocamlBlock 4 [ocamlPosKey block, ocamlWordKey offset]

private def ocamlQuantityKey : Quantity → OcamlRuntimeValue
  | .Q32 => ocamlImmediate 0
  | .Q64 => ocamlImmediate 1

private def ocamlMemvalKey : Memval → OcamlRuntimeValue
  | .Undef => ocamlImmediate 0
  | .Byte value => ocamlBlock 0 [ocamlWordKey value]
  | .Fragment value quantity index =>
      ocamlBlock 1
        [ocamlValKey value, ocamlQuantityKey quantity, ocamlNatKey index]

mutual
  private def ocamlExprKey : Csyntax.expr → OcamlRuntimeValue
    | .Eval value type =>
        ocamlBlock 0 [ocamlValKey value, ocamlTypeKey type]
    | .Evar id type =>
        ocamlBlock 1 [ocamlPosKey id, ocamlTypeKey type]
    | .Efield left field type =>
        ocamlBlock 2
          [ocamlExprKey left, ocamlPosKey field, ocamlTypeKey type]
    | .Evalof left type =>
        ocamlBlock 3 [ocamlExprKey left, ocamlTypeKey type]
    | .Ederef right type =>
        ocamlBlock 4 [ocamlExprKey right, ocamlTypeKey type]
    | .Eaddrof left type =>
        ocamlBlock 5 [ocamlExprKey left, ocamlTypeKey type]
    | .Eunop operation right type =>
        ocamlBlock 6
          [ocamlUnaryOperationKey operation, ocamlExprKey right,
           ocamlTypeKey type]
    | .Ebinop operation left right type =>
        ocamlBlock 7
          [ocamlBinaryOperationKey operation, ocamlExprKey left,
           ocamlExprKey right, ocamlTypeKey type]
    | .Ecast right type =>
        ocamlBlock 8 [ocamlExprKey right, ocamlTypeKey type]
    | .Eseqand left right type =>
        ocamlBlock 9
          [ocamlExprKey left, ocamlExprKey right, ocamlTypeKey type]
    | .Eseqor left right type =>
        ocamlBlock 10
          [ocamlExprKey left, ocamlExprKey right, ocamlTypeKey type]
    | .Econdition condition ifTrue ifFalse type =>
        ocamlBlock 11
          [ocamlExprKey condition, ocamlExprKey ifTrue,
           ocamlExprKey ifFalse, ocamlTypeKey type]
    | .Esizeof measured type =>
        ocamlBlock 12 [ocamlTypeKey measured, ocamlTypeKey type]
    | .Ealignof measured type =>
        ocamlBlock 13 [ocamlTypeKey measured, ocamlTypeKey type]
    | .Eassign left right type =>
        ocamlBlock 14
          [ocamlExprKey left, ocamlExprKey right, ocamlTypeKey type]
    | .Eassignop operation left right resultType type =>
        ocamlBlock 15
          [ocamlBinaryOperationKey operation, ocamlExprKey left,
           ocamlExprKey right, ocamlTypeKey resultType, ocamlTypeKey type]
    | .Epostincr direction left type =>
        ocamlBlock 16
          [ocamlIncrOrDecrKey direction, ocamlExprKey left,
           ocamlTypeKey type]
    | .Ecomma left right type =>
        ocamlBlock 17
          [ocamlExprKey left, ocamlExprKey right, ocamlTypeKey type]
    | .Ecall function args type =>
        ocamlBlock 18
          [ocamlExprKey function, ocamlExprListKey args, ocamlTypeKey type]
    | .Ebuiltin function typeArgs args type =>
        ocamlBlock 19
          [ocamlExternalFunctionKey function,
           ocamlTypeListKey typeArgs,
           ocamlExprListKey args, ocamlTypeKey type]
    | .Eloc block offset bitfield type =>
        ocamlBlock 20
          [ocamlPosKey block, ocamlWordKey offset,
           ocamlBitfieldKey bitfield, ocamlTypeKey type]
    | .Eparen right castType type =>
        ocamlBlock 21
          [ocamlExprKey right, ocamlTypeKey castType, ocamlTypeKey type]

  private def ocamlExprListKey : Csyntax.exprlist → OcamlRuntimeValue
    | .Enil => ocamlImmediate 0
    | .Econs expression rest =>
        ocamlBlock 0 [ocamlExprKey expression, ocamlExprListKey rest]
end

mutual
  private def ocamlStatementKey : Csyntax.statement → OcamlRuntimeValue
    | .Sskip => ocamlImmediate 0
    | .Sdo expression => ocamlBlock 0 [ocamlExprKey expression]
    | .Ssequence first second =>
        ocamlBlock 1 [ocamlStatementKey first, ocamlStatementKey second]
    | .Sifthenelse condition ifTrue ifFalse =>
        ocamlBlock 2
          [ocamlExprKey condition, ocamlStatementKey ifTrue,
           ocamlStatementKey ifFalse]
    | .Swhile condition body =>
        ocamlBlock 3 [ocamlExprKey condition, ocamlStatementKey body]
    | .Sdowhile condition body =>
        ocamlBlock 4 [ocamlExprKey condition, ocamlStatementKey body]
    | .Sfor init condition iteration body =>
        ocamlBlock 5
          [ocamlStatementKey init, ocamlExprKey condition,
           ocamlStatementKey iteration, ocamlStatementKey body]
    | .Sbreak => ocamlImmediate 1
    | .Scontinue => ocamlImmediate 2
    | .Sreturn result =>
        ocamlBlock 6 [ocamlOptionKey ocamlExprKey result]
    | .Sswitch argument cases =>
        ocamlBlock 7 [ocamlExprKey argument, ocamlLabeledStatementsKey cases]
    | .Slabel label body =>
        ocamlBlock 8 [ocamlPosKey label, ocamlStatementKey body]
    | .Sgoto label => ocamlBlock 9 [ocamlPosKey label]

  private def ocamlLabeledStatementsKey :
      Csyntax.labeled_statements → OcamlRuntimeValue
    | .LSnil => ocamlImmediate 0
    | .LScons key body rest =>
        ocamlBlock 0
          [ocamlOptionKey ocamlIntKey key, ocamlStatementKey body,
           ocamlLabeledStatementsKey rest]
end

private def ocamlFunctionKey (function : Csyntax.function) : OcamlRuntimeValue :=
  let parameterKey := ocamlPairKey ocamlPosKey ocamlTypeKey
  ocamlRecord
    [ocamlTypeKey function.fn_return,
     ocamlCallingConventionKey function.fn_callconv,
     ocamlListKey parameterKey function.fn_params,
     ocamlListKey parameterKey function.fn_vars,
     ocamlStatementKey function.fn_body]

private def ocamlFundefKey : Csyntax.fundef → OcamlRuntimeValue
  | .Internal function => ocamlBlock 0 [ocamlFunctionKey function]
  | .External function args result cc =>
      ocamlBlock 1
        [ocamlExternalFunctionKey function, ocamlTypeListKey args,
         ocamlTypeKey result, ocamlCallingConventionKey cc]

private def ocamlPTreePrimeKey (key : A → OcamlRuntimeValue) :
    PTree.tree' A → OcamlRuntimeValue
  | .Node001 right => ocamlBlock 0 [ocamlPTreePrimeKey key right]
  | .Node010 value => ocamlBlock 1 [key value]
  | .Node011 value right =>
      ocamlBlock 2 [key value, ocamlPTreePrimeKey key right]
  | .Node100 left => ocamlBlock 3 [ocamlPTreePrimeKey key left]
  | .Node101 left right =>
      ocamlBlock 4
        [ocamlPTreePrimeKey key left, ocamlPTreePrimeKey key right]
  | .Node110 left value =>
      ocamlBlock 5 [ocamlPTreePrimeKey key left, key value]
  | .Node111 left value right =>
      ocamlBlock 6
        [ocamlPTreePrimeKey key left, key value,
         ocamlPTreePrimeKey key right]

private def ocamlPTreeKey (key : A → OcamlRuntimeValue) :
    PTree.t A → OcamlRuntimeValue
  | .Empty => ocamlImmediate 0
  | .Nodes tree => ocamlBlock 0 [ocamlPTreePrimeKey key tree]

private def ocamlPMapKey (key : A → OcamlRuntimeValue)
    (map : PMap.t A) : OcamlRuntimeValue :=
  ocamlPairKey key (ocamlPTreeKey key) map

private def ocamlEnvBindingKey
    (binding : Block × Ctypes.type) : OcamlRuntimeValue :=
  ocamlPairKey ocamlPosKey ocamlTypeKey binding

private def ocamlEnvKey (environment : Csem.env) : OcamlRuntimeValue :=
  ocamlPTreeKey ocamlEnvBindingKey environment

private def ocamlZMapMemvalKey (map : ZMap.t Memval) : OcamlRuntimeValue :=
  ocamlPMapKey ocamlMemvalKey map

private def ocamlMemContentsKey
    (contents : PMap.t (ZMap.t Memval)) : OcamlRuntimeValue :=
  ocamlPMapKey ocamlZMapMemvalKey contents

/-- The fixed expression used by `Interp.ml` to observe a `Kcall` context
    closure before structural comparison. -/
def some_expr : Csyntax.expr :=
  .Eval (.Vint I32.zero) .Tvoid

/-- Source constructor rank for continuations. -/
def rank_cont : Csem.cont → Nat
  | .Kstop => 0
  | .Kdo _ => 1
  | .Kseq .. => 2
  | .Kifthenelse .. => 3
  | .Kwhile1 .. => 4
  | .Kwhile2 .. => 5
  | .Kdowhile1 .. => 6
  | .Kdowhile2 .. => 7
  | .Kfor2 .. => 8
  | .Kfor3 .. => 9
  | .Kfor4 .. => 10
  | .Kswitch1 .. => 11
  | .Kswitch2 _ => 12
  | .Kreturn _ => 13
  | .Kcall .. => 14

/-- Faithful sign-valued port of `Interp.ml`'s `compare_cont`.

    In particular, the source has no same-constructor case for `Kswitch2`:
    two such continuations fall through to equal constructor ranks, so their
    nested continuations are intentionally not compared. -/
def compare_cont : Csem.cont → Csem.cont → Ordering
  | .Kstop, .Kstop => .eq
  | .Kdo leftCont, .Kdo rightCont =>
      compare_cont leftCont rightCont
  | .Kseq leftStatement leftCont, .Kseq rightStatement rightCont =>
      match compare (ocamlStatementKey leftStatement)
          (ocamlStatementKey rightStatement) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kifthenelse leftIfTrue leftIfFalse leftCont,
      .Kifthenelse rightIfTrue rightIfFalse rightCont =>
      match compare
          (ocamlRecord
            [ocamlStatementKey leftIfTrue, ocamlStatementKey leftIfFalse])
          (ocamlRecord
            [ocamlStatementKey rightIfTrue, ocamlStatementKey rightIfFalse]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kwhile1 leftExpr leftStatement leftCont,
      .Kwhile1 rightExpr rightStatement rightCont =>
      match compare
          (ocamlRecord [ocamlExprKey leftExpr, ocamlStatementKey leftStatement])
          (ocamlRecord [ocamlExprKey rightExpr, ocamlStatementKey rightStatement]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kwhile2 leftExpr leftStatement leftCont,
      .Kwhile2 rightExpr rightStatement rightCont =>
      match compare
          (ocamlRecord [ocamlExprKey leftExpr, ocamlStatementKey leftStatement])
          (ocamlRecord [ocamlExprKey rightExpr, ocamlStatementKey rightStatement]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kdowhile1 leftExpr leftStatement leftCont,
      .Kdowhile1 rightExpr rightStatement rightCont =>
      match compare
          (ocamlRecord [ocamlExprKey leftExpr, ocamlStatementKey leftStatement])
          (ocamlRecord [ocamlExprKey rightExpr, ocamlStatementKey rightStatement]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kdowhile2 leftExpr leftStatement leftCont,
      .Kdowhile2 rightExpr rightStatement rightCont =>
      match compare
          (ocamlRecord [ocamlExprKey leftExpr, ocamlStatementKey leftStatement])
          (ocamlRecord [ocamlExprKey rightExpr, ocamlStatementKey rightStatement]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kfor2 leftExpr leftIteration leftBody leftCont,
      .Kfor2 rightExpr rightIteration rightBody rightCont =>
      match compare
          (ocamlRecord
            [ocamlExprKey leftExpr, ocamlStatementKey leftIteration,
             ocamlStatementKey leftBody])
          (ocamlRecord
            [ocamlExprKey rightExpr, ocamlStatementKey rightIteration,
             ocamlStatementKey rightBody]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kfor3 leftExpr leftIteration leftBody leftCont,
      .Kfor3 rightExpr rightIteration rightBody rightCont =>
      match compare
          (ocamlRecord
            [ocamlExprKey leftExpr, ocamlStatementKey leftIteration,
             ocamlStatementKey leftBody])
          (ocamlRecord
            [ocamlExprKey rightExpr, ocamlStatementKey rightIteration,
             ocamlStatementKey rightBody]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kfor4 leftExpr leftIteration leftBody leftCont,
      .Kfor4 rightExpr rightIteration rightBody rightCont =>
      match compare
          (ocamlRecord
            [ocamlExprKey leftExpr, ocamlStatementKey leftIteration,
             ocamlStatementKey leftBody])
          (ocamlRecord
            [ocamlExprKey rightExpr, ocamlStatementKey rightIteration,
             ocamlStatementKey rightBody]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kswitch1 leftCases leftCont, .Kswitch1 rightCases rightCont =>
      match compare (ocamlLabeledStatementsKey leftCases)
          (ocamlLabeledStatementsKey rightCases) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | .Kswitch2 _, .Kswitch2 _ => .eq
  | .Kreturn leftCont, .Kreturn rightCont =>
      compare_cont leftCont rightCont
  | .Kcall leftFunction leftEnv leftContext leftType leftCont,
      .Kcall rightFunction rightEnv rightContext rightType rightCont =>
      match compare
          (ocamlRecord
            [ocamlFunctionKey leftFunction, ocamlEnvKey leftEnv,
             ocamlExprKey (leftContext some_expr), ocamlTypeKey leftType])
          (ocamlRecord
            [ocamlFunctionKey rightFunction, ocamlEnvKey rightEnv,
             ocamlExprKey (rightContext some_expr), ocamlTypeKey rightType]) with
      | .eq => compare_cont leftCont rightCont
      | result => result
  | left, right => compare (rank_cont left) (rank_cont right)

/-- `compare_mem` assumes `nextblock` was compared first and intentionally
    compares only `mem_contents`, exactly as the OCaml source does. -/
def compare_mem (left right : Mem) : Ordering :=
  compare (ocamlMemContentsKey left.mem_contents)
    (ocamlMemContentsKey right.mem_contents)

/-- Source state-constructor rank.  `Stuckstate = 4` is a total Lean
    extension; the OCaml function asserts because stuck transitions never
    enter its `StateMap`. -/
def rank_state : Csem.state → Nat
  | .State .. => 0
  | .ExprState .. => 1
  | .Callstate .. => 2
  | .Returnstate .. => 3
  | .Stuckstate => 4

/-- Memory projection for active states.  Returning `none` totalizes the
    source's unreachable `assert false` case. -/
def mem_state : Csem.state → Option Mem
  | .State _ _ _ _ memory
  | .ExprState _ _ _ _ memory
  | .Callstate _ _ _ memory
  | .Returnstate _ _ memory => some memory
  | .Stuckstate => none

/-- Concrete port of `Interp.ml`'s runtime state comparator.

    Active states compare `nextblock` numerically first (`Camlcoq.P.compare`),
    then source-selected structural fields, continuations, and memory
    contents.  The result `.eq` is only OCaml runtime equivalence; it carries
    no claim of propositional equality between Lean states. -/
def compare_state (left right : Csem.state) : Ordering :=
  match mem_state left, mem_state right with
  | none, none => .eq
  | none, some _ => compare (rank_state left) (rank_state right)
  | some _, none => compare (rank_state left) (rank_state right)
  | some leftMemory, some rightMemory =>
      match compare leftMemory.nextblock.toNat rightMemory.nextblock.toNat with
      | .lt => .lt
      | .gt => .gt
      | .eq =>
          match left, right with
          | .State leftFunction leftStatement leftCont leftEnv _,
              .State rightFunction rightStatement rightCont rightEnv _ =>
              match compare
                  (ocamlRecord
                    [ocamlFunctionKey leftFunction,
                     ocamlStatementKey leftStatement,
                     ocamlEnvKey leftEnv])
                  (ocamlRecord
                    [ocamlFunctionKey rightFunction,
                     ocamlStatementKey rightStatement,
                     ocamlEnvKey rightEnv]) with
              | .lt => .lt
              | .gt => .gt
              | .eq =>
                  match compare_cont leftCont rightCont with
                  | .lt => .lt
                  | .gt => .gt
                  | .eq => compare_mem leftMemory rightMemory
          | .ExprState leftFunction leftExpr leftCont leftEnv _,
              .ExprState rightFunction rightExpr rightCont rightEnv _ =>
              match compare
                  (ocamlRecord
                    [ocamlFunctionKey leftFunction, ocamlExprKey leftExpr,
                     ocamlEnvKey leftEnv])
                  (ocamlRecord
                    [ocamlFunctionKey rightFunction, ocamlExprKey rightExpr,
                     ocamlEnvKey rightEnv]) with
              | .lt => .lt
              | .gt => .gt
              | .eq =>
                  match compare_cont leftCont rightCont with
                  | .lt => .lt
                  | .gt => .gt
                  | .eq => compare_mem leftMemory rightMemory
          | .Callstate leftFundef leftArgs leftCont _,
              .Callstate rightFundef rightArgs rightCont _ =>
              match compare
                  (ocamlRecord
                    [ocamlFundefKey leftFundef,
                     ocamlListKey ocamlValKey leftArgs])
                  (ocamlRecord
                    [ocamlFundefKey rightFundef,
                     ocamlListKey ocamlValKey rightArgs]) with
              | .lt => .lt
              | .gt => .gt
              | .eq =>
                  match compare_cont leftCont rightCont with
                  | .lt => .lt
                  | .gt => .gt
                  | .eq => compare_mem leftMemory rightMemory
          | .Returnstate leftResult leftCont _,
              .Returnstate rightResult rightCont _ =>
              match compare (ocamlValKey leftResult) (ocamlValKey rightResult) with
              | .lt => .lt
              | .gt => .gt
              | .eq =>
                  match compare_cont leftCont rightCont with
                  | .lt => .lt
                  | .gt => .gt
                  | .eq => compare_mem leftMemory rightMemory
          | _, _ => compare (rank_state left) (rank_state right)

/-! ## Pure state and trace rendering -/

/-- All process-global inputs used by `Interp.ml`'s state printer, made
    explicit for a pure rendering boundary. -/
structure RenderContext : Type where
  atom : Ident → String
  program : Csyntax.program
  ge : Csem.genv

private def sameFunction (left right : Csyntax.function) : Bool :=
  compare (ocamlFunctionKey left) (ocamlFunctionKey right) == .eq

private def sameFundef (left right : Csyntax.fundef) : Bool :=
  compare (ocamlFundefKey left) (ocamlFundefKey right) == .eq

/-- Find the source name of a function definition.  Extracted OCaml uses
    physical identity here; the value-based Lean port uses the same structural
    representation already used by the source-runtime state comparator. -/
def name_of_fundef (atom : Ident → String) (program : Csyntax.program)
    (fd : Csyntax.fundef) : String :=
  let rec find : List (Ident × Globdef Csyntax.fundef Ctypes.type) → String
    | [] => "<unknown function>"
    | (id, .Gfun candidate) :: rest =>
        if sameFundef fd candidate then atom id else find rest
    | (_, .Gvar _) :: rest => find rest
  find program.prog_defs

/-- Find the source name of an internal function value. -/
def name_of_function (atom : Ident → String) (program : Csyntax.program)
    (function : Csyntax.function) : String :=
  let rec find : List (Ident × Globdef Csyntax.fundef Ctypes.type) → String
    | [] => "<unknown function>"
    | (id, .Gfun (.Internal candidate)) :: rest =>
        if sameFunction function candidate then atom id else find rest
    | _ :: rest => find rest
  find program.prog_defs

/-- Invert the block component of a local-variable environment. -/
def invert_local_variable (environment : Csem.env) (block : Block) : Option Ident :=
  PTree.fold
    (fun result id binding => if block = binding.1 then some id else result)
    environment none

/-- Render pointer provenance, preferring a local variable over a global
    symbol exactly as the source interpreter's pointer hook does. -/
def render_pointer (atom : Ident → String) (ge : Csem.genv)
    (environment : Csem.env) (pointer : Block × Ptrofs) : String :=
  match invert_local_variable environment pointer.1 with
  | some id => print_id_ofs atom id pointer.2
  | none =>
      match Genv.invert_symbol ge.genv_genv pointer.1 with
      | some id => print_id_ofs atom id pointer.2
      | none => ""

/-- Render an untyped semantic value as `PrintCsyntax.print_value`. -/
def render_value (context : RenderContext) (environment : Csem.env)
    (value : Val) : String :=
  PrintCsyntax.renderExpr context.atom
    (render_pointer context.atom context.ge environment) 0
    (.Eval value .Tvoid)

private def renderValueList (context : RenderContext) (values : List Val) : String :=
  String.intercalate ", "
    (values.map (render_value context (PTree.empty (Block × Ctypes.type))))

/-- Render one semantic state in the compact textual form used by
    `Interp.ml`'s full trace and undefined-behavior diagnostics. -/
def render_state (context : RenderContext) : Csem.state → String
  | .State function statement _ environment _ =>
      "in function " ++ name_of_function context.atom context.program function ++
        ", statement " ++
        PrintCsyntax.print_stmt context.atom
          (render_pointer context.atom context.ge environment) statement
  | .ExprState function expression _ environment _ =>
      "in function " ++ name_of_function context.atom context.program function ++
        ", expression " ++
        PrintCsyntax.renderExpr context.atom
          (render_pointer context.atom context.ge environment) 0 expression
  | .Callstate function arguments _ _ =>
      "calling " ++ name_of_fundef context.atom context.program function ++
        "(" ++ renderValueList context arguments ++ ")"
  | .Returnstate result _ _ =>
      "returning " ++
        render_value context (PTree.empty (Block × Ctypes.type)) result
  | .Stuckstate => "stuck after an undefined expression"

/-- The outer `hov 2` diagnostic box in `Interp.ml`, at OCaml Format's
    default 78-column margin.  Callback strings advance the formatter column
    by their byte length, even when they contain literal newline bytes.
    Expression/statement interiors retain PrintCsyntax's compact rendering. -/
private def diagnosticBreak (column : Nat) (head body : String) : String :=
  if column + head.utf8ByteSize + 1 + body.utf8ByteSize <= 78 then
    head ++ " " ++ body
  else
    head ++ "\n" ++ repeatChar ' ' (min 68 (column + 2)) ++ body

private def renderStuckState (column : Nat) (context : RenderContext)
    (state : Csem.state) : String :=
  match state with
  | .State function statement _ environment _ =>
      diagnosticBreak column
        ("Stuck state: in function " ++ name_of_function context.atom context.program function ++
          ", statement")
        (PrintCsyntax.print_stmt context.atom
          (render_pointer context.atom context.ge environment) statement)
  | .ExprState function expression _ environment _ =>
      diagnosticBreak column
        ("Stuck state: in function " ++ name_of_function context.atom context.program function ++
          ", expression")
        (PrintCsyntax.renderExpr context.atom
          (render_pointer context.atom context.ge environment) 0 expression)
  | .Callstate function arguments _ _ =>
      diagnosticBreak column "Stuck state: calling"
        (name_of_fundef context.atom context.program function ++
          "(" ++ renderValueList context arguments ++ ")")
  | .Returnstate result _ _ =>
      diagnosticBreak column "Stuck state: returning"
        (render_value context (PTree.empty (Block × Ctypes.type)) result)
  | .Stuckstate => "Stuck state: " ++ render_state context state

private def renderStuckExpression (context : RenderContext) (state : Csem.state)
    (expression : Csyntax.expr) : String :=
  let environment :=
    match state with
    | .State _ _ _ environment _ | .ExprState _ _ _ environment _ => environment
    | _ => PTree.empty (Block × Ctypes.type)
  diagnosticBreak 0 "Stuck subexpression:"
    (PrintCsyntax.renderExpr context.atom
      (render_pointer context.atom context.ge environment) 0 expression) ++ "\n"

/-- Render one source-ordered presentation item at an explicit trace level.
    Level 0 retains callback bytes and fatal diagnostics, level 1 adds
    observable events and termination, and level 2 adds states and reduction
    arrows.  Levels above 2 have the same behavior as level 2, as upstream. -/
def render_presentation_event_at (column traceLevel : Nat) (context : RenderContext) :
    PresentationEvent → String
  | .state point state _ =>
      if traceLevel < 2 then ""
      else
        match point.stateId with
        | none => "Time " ++ toString point.time ++ ": " ++ render_state context state ++ "\n"
        | some stateId =>
            "State " ++ toString point.time ++ "." ++ toString stateId ++ ": " ++
              render_state context state ++ "\n"
  | .callback _ output => output
  | .observable point event =>
      if traceLevel < 1 then ""
      else
        "Time " ++ toString point.time ++ ": observable event: " ++
          print_event context.atom event ++ "\n"
  | .selectedTransition _ _ rule =>
      if traceLevel < 2 then "" else "--[" ++ rule ++ "]-->\n"
  | .allTransition point rule targetId =>
      if traceLevel < 2 then ""
      else
        "Transition state " ++ toString point.time ++ "." ++
          (point.stateId.map toString).getD "?" ++ " --[" ++ rule ++
          "]--> state " ++ toString (point.time + 1) ++ "." ++
          toString targetId ++ "\n"
  | .terminated point code =>
      if traceLevel < 1 then ""
      else
        "Time " ++ toString point.time ++
          ": program terminated (exit code = " ++ toString (I32.signed code) ++ ")\n"
  | .stuck _ state _ expressions =>
      renderStuckState column context state ++ "\n" ++
        String.join (expressions.map (renderStuckExpression context state)) ++
        "ERROR: Undefined behavior\n"

/-- Render an isolated event, starting at the left margin. -/
def render_presentation_event (traceLevel : Nat) (context : RenderContext)
    (event : PresentationEvent) : String :=
  render_presentation_event_at 0 traceLevel context event

/-- `Format.print_string` does not interpret embedded newlines as layout
    commands.  Other visible presentation events end with `@.`, which resets
    the formatter column; suppressed events leave it unchanged. -/
def presentation_column_after (column : Nat) (event : PresentationEvent)
    (rendered : String) : Nat :=
  match event with
  | .callback _ output => column + output.length
  | _ => if rendered.isEmpty then column else 0

/-- Render a complete recorded execution without rerunning callbacks or
    semantic transitions. -/
def render_presentation (traceLevel : Nat) (context : RenderContext)
    (events : List PresentationEvent) : String :=
  let (_, outputsRev) := events.foldl (fun (column, outputsRev) event =>
    let output := render_presentation_event_at column traceLevel context event
    (presentation_column_after column event output, output :: outputsRev)) (0, [])
  String.join outputsRev.reverse

/-! ## Comparator-verified `All` exploration -/

/-- Executable equality at the `Csem.state` boundary.

    `same_refl` prevents false negatives for equal states, while
    `eq_of_same` prevents the explorer from merging unequal states.  Together
    they make `same` an exact Boolean decision procedure for propositional
    state equality without postulating a global `DecidableEq Csem.state`. -/
structure StateComparator : Type where
  same : Csem.state → Csem.state → Bool
  same_refl : ∀ state, same state state = true
  eq_of_same : ∀ {left right}, same left right = true → left = right

namespace StateComparator

@[simp] theorem same_self (comparator : StateComparator) (state : Csem.state) :
    comparator.same state state = true :=
  comparator.same_refl state

/-- The proof fields of `StateComparator` expose its full equality contract. -/
theorem same_eq_true_iff (comparator : StateComparator)
    (left right : Csem.state) :
    comparator.same left right = true ↔ left = right := by
  constructor
  · exact comparator.eq_of_same
  · intro h
    subst right
    exact comparator.same_refl left

end StateComparator

/-- Why comparator-driven `All` exploration stopped.  `completed` means that
    the successor frontier became empty; otherwise the explicit round bound
    was reached. -/
inductive AllExecutionStatus : Type where
  | completed
  | fuelExhausted
  deriving DecidableEq, Repr

/-- One source-ordered transition between two OCaml-style numbered levels. -/
structure AllExecutionTransition : Type where
  time : Nat
  sourceId : Nat
  rule : String
  trace : Trace
  targetId : Nat

/-- Callback-owned bytes produced while stepping one numbered state. -/
structure AllCallbackOutput : Type where
  time : Nat
  stateId : Nat
  output : String

/-- A final state encountered during bounded `All` exploration. -/
structure AllTerminationReport : Type where
  time : Nat
  stateId : Nat
  code : Int32
  state : Csem.state
  world : World
  output : String

/-- An undefined state encountered during bounded `All` exploration. -/
structure AllStuckReport : Type where
  time : Nat
  stateId : Nat
  state : Csem.state
  world : World
  output : String
  stuckExpressions : List Csyntax.expr

/-- Complete driver-visible result of bounded comparator-driven `All`
    exploration.  IDs are local to `time`; every generated level starts at ID
    1, and `execute_all_fuel` also seeds its initial level at ID 1. -/
structure AllExecutionReport : Type where
  status : AllExecutionStatus
  time : Nat
  transitions : List AllExecutionTransition
  terminated : List AllTerminationReport
  stuck : List AllStuckReport
  callbackOutputs : List AllCallbackOutput
  capturedOutput : String
  frontier : List FrontierState

/-- Process-level outcome for the source-order `All` runtime.  Unlike
    `AllExecutionStatus`, this records the first undefined state as a distinct
    stopping reason. -/
inductive AllRuntimeStatus : Type where
  | completed
  | stuck
  | fuelExhausted
  deriving DecidableEq, Repr

/-- Early-stopping `All` result for the IO adapter.

    `stuck` is the unique first source-ordered undefined state when `status`
    is `.stuck`.  `frontier` is meaningful on fuel exhaustion and is empty for
    process-ending completion or undefined behavior. -/
structure AllRuntimeReport : Type where
  status : AllRuntimeStatus
  time : Nat
  transitions : List AllExecutionTransition
  terminated : List AllTerminationReport
  stuck : Option AllStuckReport
  callbackOutputs : List AllCallbackOutput
  capturedOutput : String
  presentation : List PresentationEvent
  frontier : List FrontierState

private structure DeduplicatingAdvance : Type where
  next : List FrontierState
  transitions : List AllExecutionTransition
  terminated : List AllTerminationReport
  stuck : List AllStuckReport
  callbackOutputs : List AllCallbackOutput
  capturedOutput : String

private structure DeduplicatingAdvanceAcc : Type where
  nextRev : List FrontierState
  transitionsRev : List AllExecutionTransition
  terminatedRev : List AllTerminationReport
  stuckRev : List AllStuckReport
  callbackOutputsRev : List AllCallbackOutput
  outputRev : List String
  nextId : Nat

private structure EarlyDeduplicatingAdvance : Type where
  next : List FrontierState
  transitions : List AllExecutionTransition
  terminated : List AllTerminationReport
  stuck : Option AllStuckReport
  callbackOutputs : List AllCallbackOutput
  capturedOutput : String
  presentation : List PresentationEvent

/-- An existing representative accompanied by the equality that makes reuse
    of its ID sound. -/
private structure MatchedFrontierState (candidate : Csem.state) : Type where
  entry : FrontierState
  state_eq : candidate = entry.state

/-- Find the already-numbered representative of a state in the next level.
    The list contains only first representatives; its order is immaterial to
    equality lookup and is reversed only to make insertion constant-time. -/
private def findComparedState (comparator : StateComparator)
    (candidate : Csem.state) : List FrontierState →
    Option (MatchedFrontierState candidate)
  | [] => none
  | entry :: rest =>
      if hsame : comparator.same candidate entry.state = true then
        some { entry := entry, state_eq := comparator.eq_of_same hsame }
      else
        findComparedState comparator candidate rest

/-- Add one source state's reductions to a shared next-level accumulator.
    A repeated state targets its first ID and leaves that representative's
    world untouched. -/
private def addComparedSuccessors (comparator : StateComparator)
    (time sourceId : Nat) : List Successor →
    DeduplicatingAdvanceAcc → DeduplicatingAdvanceAcc
  | [], acc => acc
  | step :: rest, acc =>
      match findComparedState comparator step.state acc.nextRev with
      | some matched =>
          let transition : AllExecutionTransition :=
            { time := time
              sourceId := sourceId
              rule := step.rule
              trace := step.trace
              targetId := matched.entry.id }
          addComparedSuccessors comparator time sourceId rest
            { acc with transitionsRev := transition :: acc.transitionsRev }
      | none =>
          let target : FrontierState :=
            { id := acc.nextId, state := step.state, world := step.world }
          let transition : AllExecutionTransition :=
            { time := time
              sourceId := sourceId
              rule := step.rule
              trace := step.trace
              targetId := target.id }
          addComparedSuccessors comparator time sourceId rest
            { acc with
              nextRev := target :: acc.nextRev
              transitionsRev := transition :: acc.transitionsRev
              nextId := acc.nextId + 1 }

/-- Advance one complete level in source order.  The `nextId := 1` seed and
    shared accumulator reproduce `StateMap.empty` plus `numseen := 1` from
    `Interp.ml`; reversing at the end reproduces its `List.rev nextstates`. -/
private def advanceFrontierWith (comparator : StateComparator)
    (time : Nat) (ge : Csem.genv) (callbacks : ExecutionCallbacks)
    (frontier : List FrontierState) : DeduplicatingAdvance :=
  let external := semanticExternalRunner callbacks.external
  let rec visit : List FrontierState → DeduplicatingAdvanceAcc →
      DeduplicatingAdvance
    | [], acc =>
        { next := acc.nextRev.reverse
          transitions := acc.transitionsRev.reverse
          terminated := acc.terminatedRev.reverse
          stuck := acc.stuckRev.reverse
          callbackOutputs := acc.callbackOutputsRev.reverse
          capturedOutput := String.intercalate "" acc.outputRev.reverse }
    | entry :: rest, acc =>
        let captured := do_step_capturing ge callbacks entry.world entry.state
        let callbackOutputsRev :=
          if captured.output.isEmpty then
            acc.callbackOutputsRev
          else
            { time := time, stateId := entry.id, output := captured.output } ::
              acc.callbackOutputsRev
        let acc :=
          { acc with
            callbackOutputsRev := callbackOutputsRev
            outputRev := captured.output :: acc.outputRev }
        match captured.step with
        | .terminated code =>
            let termination : AllTerminationReport :=
              { time := time
                stateId := entry.id
                code := code
                state := entry.state
                world := entry.world
                output := captured.output }
            visit rest
              { acc with terminatedRev := termination :: acc.terminatedRev }
        | .stuck =>
            let stuck : AllStuckReport :=
              { time := time
                stateId := entry.id
                state := entry.state
                world := entry.world
                output := captured.output
                stuckExpressions :=
                  diagnose_stuck_state ge external callbacks.inlineAsm
                    entry.world entry.state }
            visit rest { acc with stuckRev := stuck :: acc.stuckRev }
        | .successors successors =>
            visit rest
              (addComparedSuccessors comparator time entry.id successors acc)
  visit frontier
    { nextRev := []
      transitionsRev := []
      terminatedRev := []
      stuckRev := []
      callbackOutputsRev := []
      outputRev := []
      nextId := 1 }

/-- Explore every successor for at most `fuel` complete levels, using an exact
    executable state comparator for the per-level `StateMap` operation.

    Current states and their reductions are visited in source order.  Equal
    next states share the first assigned ID and retain the first successor's
    world.  IDs restart at 1 on each level, so transitions carry their source
    `time`.  Callback bytes, traces, final states, and stuck diagnostics remain
    explicit data even though this pure API never prints or exits. -/
def explore_all_fuel_with (fuel : Nat) (comparator : StateComparator)
    (ge : Csem.genv) (callbacks : ExecutionCallbacks)
    (initial : List FrontierState) : AllExecutionReport :=
  let rec loop : Nat → Nat → List FrontierState → AllExecutionReport →
      AllExecutionReport
    | 0, time, frontier, report =>
        { report with
          status := if frontier.isEmpty then .completed else .fuelExhausted
          time := time
          frontier := frontier }
    | remaining + 1, time, frontier, report =>
        if frontier.isEmpty then
          { report with status := .completed, time := time, frontier := [] }
        else
          let advanced := advanceFrontierWith comparator time ge callbacks frontier
          let report' : AllExecutionReport :=
            { status := if advanced.next.isEmpty then .completed else .fuelExhausted
              time := time + 1
              transitions := report.transitions ++ advanced.transitions
              terminated := report.terminated ++ advanced.terminated
              stuck := report.stuck ++ advanced.stuck
              callbackOutputs := report.callbackOutputs ++ advanced.callbackOutputs
              capturedOutput := report.capturedOutput ++ advanced.capturedOutput
              frontier := advanced.next }
          if advanced.next.isEmpty then
            report'
          else
            loop remaining (time + 1) advanced.next report'
  loop fuel 0 initial
    { status := if initial.isEmpty then .completed else .fuelExhausted
      time := 0
      transitions := []
      terminated := []
      stuck := []
      callbackOutputs := []
      capturedOutput := ""
      frontier := initial }

/-! ## Source `StateMap` exploration with the OCaml runtime comparator -/

/-- Find the first next-level representative that the concrete OCaml runtime
    comparator identifies with `candidate`.  Unlike `findComparedState`, this
    returns no equality proof: `.eq` here is intentionally coarser than Lean
    propositional equality. -/
private def findOcamlComparedState (candidate : Csem.state) :
    List FrontierState → Option FrontierState
  | [] => none
  | entry :: rest =>
      if compare_state candidate entry.state = .eq then
        some entry
      else
        findOcamlComparedState candidate rest

/-- Add reductions in source order using `compare_state = .eq` as the
    concrete `StateMap` key equivalence.  The first representative owns both
    the ID and world for the whole next level. -/
private def addOcamlComparedSuccessors (time sourceId : Nat) :
    List Successor → DeduplicatingAdvanceAcc → DeduplicatingAdvanceAcc
  | [], acc => acc
  | step :: rest, acc =>
      match findOcamlComparedState step.state acc.nextRev with
      | some representative =>
          let transition : AllExecutionTransition :=
            { time := time
              sourceId := sourceId
              rule := step.rule
              trace := step.trace
              targetId := representative.id }
          addOcamlComparedSuccessors time sourceId rest
            { acc with transitionsRev := transition :: acc.transitionsRev }
      | none =>
          let target : FrontierState :=
            { id := acc.nextId, state := step.state, world := step.world }
          let transition : AllExecutionTransition :=
            { time := time
              sourceId := sourceId
              rule := step.rule
              trace := step.trace
              targetId := target.id }
          addOcamlComparedSuccessors time sourceId rest
            { acc with
              nextRev := target :: acc.nextRev
              transitionsRev := transition :: acc.transitionsRev
              nextId := acc.nextId + 1 }

/-- One complete OCaml-comparator level.  Traversal, callback capture,
    termination/stuck reporting, reversal, and ID allocation are kept
    source-shaped and parallel to `advanceFrontierWith`; only the deliberately
    unproved key equivalence differs. -/
private def advanceFrontierOcaml (time : Nat) (ge : Csem.genv)
    (callbacks : ExecutionCallbacks)
    (frontier : List FrontierState) : DeduplicatingAdvance :=
  let external := semanticExternalRunner callbacks.external
  let rec visit : List FrontierState → DeduplicatingAdvanceAcc →
      DeduplicatingAdvance
    | [], acc =>
        { next := acc.nextRev.reverse
          transitions := acc.transitionsRev.reverse
          terminated := acc.terminatedRev.reverse
          stuck := acc.stuckRev.reverse
          callbackOutputs := acc.callbackOutputsRev.reverse
          capturedOutput := String.intercalate "" acc.outputRev.reverse }
    | entry :: rest, acc =>
        let captured := do_step_capturing ge callbacks entry.world entry.state
        let callbackOutputsRev :=
          if captured.output.isEmpty then
            acc.callbackOutputsRev
          else
            { time := time, stateId := entry.id, output := captured.output } ::
              acc.callbackOutputsRev
        let acc :=
          { acc with
            callbackOutputsRev := callbackOutputsRev
            outputRev := captured.output :: acc.outputRev }
        match captured.step with
        | .terminated code =>
            let termination : AllTerminationReport :=
              { time := time
                stateId := entry.id
                code := code
                state := entry.state
                world := entry.world
                output := captured.output }
            visit rest
              { acc with terminatedRev := termination :: acc.terminatedRev }
        | .stuck =>
            let stuck : AllStuckReport :=
              { time := time
                stateId := entry.id
                state := entry.state
                world := entry.world
                output := captured.output
                stuckExpressions :=
                  diagnose_stuck_state ge external callbacks.inlineAsm
                    entry.world entry.state }
            visit rest { acc with stuckRev := stuck :: acc.stuckRev }
        | .successors successors =>
            visit rest
              (addOcamlComparedSuccessors time entry.id successors acc)
  visit frontier
    { nextRev := []
      transitionsRev := []
      terminatedRev := []
      stuckRev := []
      callbackOutputsRev := []
      outputRev := []
      nextId := 1 }

private def addOcamlComparedSuccessorsEarly (point : PresentationPoint)
    (sourceId : Nat) : List Successor → DeduplicatingAdvanceAcc →
    List PresentationEvent → DeduplicatingAdvanceAcc × List PresentationEvent
  | [], acc, presentationRev => (acc, presentationRev)
  | step :: rest, acc, presentationRev =>
      match findOcamlComparedState step.state acc.nextRev with
      | some representative =>
          let transition : AllExecutionTransition :=
            { time := point.time
              sourceId := sourceId
              rule := step.rule
              trace := step.trace
              targetId := representative.id }
          addOcamlComparedSuccessorsEarly point sourceId rest
            { acc with transitionsRev := transition :: acc.transitionsRev }
            (.allTransition point step.rule representative.id :: presentationRev)
      | none =>
          let target : FrontierState :=
            { id := acc.nextId, state := step.state, world := step.world }
          let transition : AllExecutionTransition :=
            { time := point.time
              sourceId := sourceId
              rule := step.rule
              trace := step.trace
              targetId := target.id }
          addOcamlComparedSuccessorsEarly point sourceId rest
            { acc with
              nextRev := target :: acc.nextRev
              transitionsRev := transition :: acc.transitionsRev
              nextId := acc.nextId + 1 }
            (.allTransition point step.rule target.id :: presentationRev)

/-- Advance one source level, aborting immediately on the first undefined
    state.  All level-state presentation records are emitted before stepping,
    matching `explore_all`; no callback or transition belonging to a later
    state is evaluated after the stop. -/
private def advanceFrontierOcamlEarly (time : Nat) (ge : Csem.genv)
    (callbacks : ExecutionCallbacks)
    (frontier : List FrontierState) : EarlyDeduplicatingAdvance :=
  let external := semanticExternalRunner callbacks.external
  let finish (acc : DeduplicatingAdvanceAcc) (stuck : Option AllStuckReport)
      (presentationRev : List PresentationEvent) : EarlyDeduplicatingAdvance :=
    { next := acc.nextRev.reverse
      transitions := acc.transitionsRev.reverse
      terminated := acc.terminatedRev.reverse
      stuck := stuck
      callbackOutputs := acc.callbackOutputsRev.reverse
      capturedOutput := String.intercalate "" acc.outputRev.reverse
      presentation := presentationRev.reverse }
  let initialPresentationRev :=
    frontier.foldl
      (fun presentationRev entry =>
        .state (presentationPoint time (some entry.id)) entry.state entry.world ::
          presentationRev)
      []
  let rec visit : List FrontierState → DeduplicatingAdvanceAcc →
      List PresentationEvent → EarlyDeduplicatingAdvance
    | [], acc, presentationRev => finish acc none presentationRev
    | entry :: rest, acc, presentationRev =>
        let point := presentationPoint time (some entry.id)
        let captured := do_step_capturing ge callbacks entry.world entry.state
        let callbackOutputsRev :=
          if captured.output.isEmpty then
            acc.callbackOutputsRev
          else
            { time := time, stateId := entry.id, output := captured.output } ::
              acc.callbackOutputsRev
        let acc :=
          { acc with
            callbackOutputsRev := callbackOutputsRev
            outputRev := captured.output :: acc.outputRev }
        let presentationRev :=
          addCallbackPresentationRev point captured.output presentationRev
        match captured.step with
        | .terminated code =>
            let termination : AllTerminationReport :=
              { time := time
                stateId := entry.id
                code := code
                state := entry.state
                world := entry.world
                output := captured.output }
            visit rest
              { acc with terminatedRev := termination :: acc.terminatedRev }
              (.terminated point code :: presentationRev)
        | .stuck =>
            let stuckExpressions :=
              diagnose_stuck_state ge external callbacks.inlineAsm
                entry.world entry.state
            let stuck : AllStuckReport :=
              { time := time
                stateId := entry.id
                state := entry.state
                world := entry.world
                output := captured.output
                stuckExpressions := stuckExpressions }
            finish acc (some stuck)
              (.stuck point entry.state entry.world stuckExpressions :: presentationRev)
        | .successors successors =>
            let presentationRev :=
              addSuccessorTracePresentationRev point successors presentationRev
            let (acc, presentationRev) :=
              addOcamlComparedSuccessorsEarly point entry.id successors acc presentationRev
            visit rest acc presentationRev
  visit frontier
    { nextRev := []
      transitionsRev := []
      terminatedRev := []
      stuckRev := []
      callbackOutputsRev := []
      outputRev := []
      nextId := 1 }
    initialPresentationRev

/-- Bounded source-runtime `All` exploration with process-level early stop.

    The first source-ordered undefined state ends the run immediately.  Its
    own callback bytes are retained because `printf` precedes semantic failure
    in `Interp.ml`; callbacks for all later states are neither evaluated nor
    reported. -/
def explore_all_fuel_ocaml_early (fuel : Nat) (ge : Csem.genv)
    (callbacks : ExecutionCallbacks)
    (initial : List FrontierState) : AllRuntimeReport :=
  let rec loop : Nat → Nat → List FrontierState → AllRuntimeReport →
      AllRuntimeReport
    | 0, time, frontier, report =>
        { report with
          status := if frontier.isEmpty then .completed else .fuelExhausted
          time := time
          frontier := frontier }
    | remaining + 1, time, frontier, report =>
        if frontier.isEmpty then
          { report with status := .completed, time := time, frontier := [] }
        else
          let advanced := advanceFrontierOcamlEarly time ge callbacks frontier
          let report' : AllRuntimeReport :=
            { status := if advanced.next.isEmpty then .completed else .fuelExhausted
              time := time + 1
              transitions := report.transitions ++ advanced.transitions
              terminated := report.terminated ++ advanced.terminated
              stuck := advanced.stuck
              callbackOutputs := report.callbackOutputs ++ advanced.callbackOutputs
              capturedOutput := report.capturedOutput ++ advanced.capturedOutput
              presentation := report.presentation ++ advanced.presentation
              frontier := advanced.next }
          match advanced.stuck with
          | some _ => { report' with status := .stuck, time := time, frontier := [] }
          | none =>
              if advanced.next.isEmpty then
                report'
              else
                loop remaining (time + 1) advanced.next report'
  loop fuel 0 initial
    { status := if initial.isEmpty then .completed else .fuelExhausted
      time := 0
      transitions := []
      terminated := []
      stuck := none
      callbackOutputs := []
      capturedOutput := ""
      presentation := []
      frontier := initial }

/-- Bounded `Mode.All` exploration using the concrete comparator ported from
    `Interp.ml`.

    This API reproduces source `StateMap` behavior but is intentionally not an
    alias for `explore_all_fuel_with`: comparator equality may merge
    propositionally unequal Lean states.  Current states and reductions are
    visited in source order, IDs restart at 1 for each generated level, and a
    duplicate retains the first representative's ID and world. -/
def explore_all_fuel_ocaml (fuel : Nat) (ge : Csem.genv)
    (callbacks : ExecutionCallbacks)
    (initial : List FrontierState) : AllExecutionReport :=
  let rec loop : Nat → Nat → List FrontierState → AllExecutionReport →
      AllExecutionReport
    | 0, time, frontier, report =>
        { report with
          status := if frontier.isEmpty then .completed else .fuelExhausted
          time := time
          frontier := frontier }
    | remaining + 1, time, frontier, report =>
        if frontier.isEmpty then
          { report with status := .completed, time := time, frontier := [] }
        else
          let advanced := advanceFrontierOcaml time ge callbacks frontier
          let report' : AllExecutionReport :=
            { status := if advanced.next.isEmpty then .completed else .fuelExhausted
              time := time + 1
              transitions := report.transitions ++ advanced.transitions
              terminated := report.terminated ++ advanced.terminated
              stuck := report.stuck ++ advanced.stuck
              callbackOutputs := report.callbackOutputs ++ advanced.callbackOutputs
              capturedOutput := report.capturedOutput ++ advanced.capturedOutput
              frontier := advanced.next }
          if advanced.next.isEmpty then
            report'
          else
            loop remaining (time + 1) advanced.next report'
  loop fuel 0 initial
    { status := if initial.isEmpty then .completed else .fuelExhausted
      time := 0
      transitions := []
      terminated := []
      stuck := []
      callbackOutputs := []
      capturedOutput := ""
      frontier := initial }

structure Initial : Type where
  program : Csyntax.program
  ge : Csem.genv
  state : Csem.state
  world : World

/-- Prepare a program for execution, including the source interpreter's
    separate world memory.  The caller supplies the atom chosen for `%main%`. -/
def prepare (prog : Csyntax.program) (generatedMainId : Ident) :
    Option Initial := do
  let prog' ← fixup_main prog generatedMainId
  let worldProg := world_program prog'
  let worldGe := Csem.globalenv worldProg
  let worldMem ← Genv.init_mem (Ctypes.program_of_program worldProg)
  let (ge, state) ← Cexec.do_initial_state prog'
  some { program := prog', ge := ge, state := state, world := (world worldGe worldMem) }

/-- Source-level preparation failures that OCaml reported before entering an
    exploration loop. -/
inductive PreparationError : Type where
  | noEntryFunction
  | wrongEntryType
  | worldMemoryUndefined
  | initialStateUndefined
  deriving DecidableEq, Repr

/-- Diagnostic-preserving version of `prepare`.  The order of world-memory
    and semantic-state initialization matches `Interp.ml`'s `execute`. -/
def prepareDetailed (prog : Csyntax.program) (generatedMainId : Ident) :
    Except PreparationError Initial :=
  match find_main_function prog.prog_main prog.prog_defs with
  | none => .error .noEntryFunction
  | some _ =>
      match fixup_main prog generatedMainId with
      | none => .error .wrongEntryType
      | some prog' =>
          let worldProg := world_program prog'
          let worldGe := Csem.globalenv worldProg
          match Genv.init_mem (Ctypes.program_of_program worldProg) with
          | none => .error .worldMemoryUndefined
          | some worldMem =>
              match Cexec.do_initial_state prog' with
              | none => .error .initialStateUndefined
              | some (ge, state) =>
                  .ok
                    { program := prog'
                      ge := ge
                      state := state
                      world := world worldGe worldMem }

/-- Prepared execution context plus a source-ordered single-path report.  The
    retained fixed-up program and global environment are the inputs needed by
    the state renderer in the IO adapter. -/
structure OrderedExecutionRun : Type where
  initial : Initial
  execution : OrderedExecutionReport

/-- Prepared execution context plus an early-stopping source-runtime `All`
    report. -/
structure AllRuntimeRun : Type where
  initial : Initial
  execution : AllRuntimeReport

/-- Bounded, non-exiting whole-program execution for `First` and `Random`
    modes.  `Config.trace` controls only eventual presentation in the OCaml
    driver, so the pure report deliberately retains every transition and
    event.  `All` mode returns `unsupportedAllMode`; use `execute_all_fuel`
    with an exact proof-carrying comparator, or `execute_all_fuel_ocaml` for
    the source runtime equivalence.  The older `explore_all_fuel` API remains
    non-deduplicating for source compatibility. -/
def execute_fuel (fuel : Nat) (config : Config) (callbacks : ExecutionCallbacks)
    (prog : Csyntax.program) (generatedMainId : Ident) :
    Except PreparationError ExecutionReport :=
  match prepareDetailed prog generatedMainId with
  | .error error => .error error
  | .ok initial =>
      .ok (explore_one_fuel fuel config.mode initial.ge callbacks
        initial.state initial.world)

/-- Ordered-presentation variant of `execute_fuel`.  Existing callers can
    continue using `execute_fuel`; the IO adapter uses this result to render
    trace levels without re-executing callbacks or semantic steps. -/
def execute_fuel_ordered (fuel : Nat) (config : Config)
    (callbacks : ExecutionCallbacks) (prog : Csyntax.program)
    (generatedMainId : Ident) : Except PreparationError OrderedExecutionRun :=
  match prepareDetailed prog generatedMainId with
  | .error error => .error error
  | .ok initial =>
      .ok
        { initial := initial
          execution := explore_one_fuel_ordered fuel config.mode initial.ge callbacks
            initial.state initial.world }

/-- Bounded, non-exiting whole-program execution of `Mode.All`.

    Preparation is identical to `execute_fuel`.  The initial state is numbered
    `0.1`; `explore_all_fuel_with` then resets successor numbering to 1 at
    every level and applies the supplied proof-carrying comparator exactly as
    the OCaml interpreter applies its `StateMap`. -/
def execute_all_fuel (fuel : Nat) (comparator : StateComparator)
    (callbacks : ExecutionCallbacks) (prog : Csyntax.program)
    (generatedMainId : Ident) : Except PreparationError AllExecutionReport :=
  match prepareDetailed prog generatedMainId with
  | .error error => .error error
  | .ok initial =>
      .ok (explore_all_fuel_with fuel comparator initial.ge callbacks
        [{ id := 1, state := initial.state, world := initial.world }])

/-- Bounded, non-exiting whole-program `Mode.All` execution with the concrete
    OCaml runtime comparator.  Preparation and report data are identical to
    `execute_all_fuel`; only the explicitly non-proof-carrying deduplication
    equivalence differs. -/
def execute_all_fuel_ocaml (fuel : Nat) (callbacks : ExecutionCallbacks)
    (prog : Csyntax.program) (generatedMainId : Ident) :
    Except PreparationError AllExecutionReport :=
  match prepareDetailed prog generatedMainId with
  | .error error => .error error
  | .ok initial =>
      .ok (explore_all_fuel_ocaml fuel initial.ge callbacks
        [{ id := 1, state := initial.state, world := initial.world }])

/-- Process-level `Mode.All` runner for the IO adapter.  It uses the concrete
    OCaml comparator, retains the fixed-up rendering context, and stops at the
    first source-ordered undefined state. -/
def execute_all_fuel_ocaml_early (fuel : Nat) (callbacks : ExecutionCallbacks)
    (prog : Csyntax.program) (generatedMainId : Ident) :
    Except PreparationError AllRuntimeRun :=
  match prepareDetailed prog generatedMainId with
  | .error error => .error error
  | .ok initial =>
      .ok
        { initial := initial
          execution := explore_all_fuel_ocaml_early fuel initial.ge callbacks
            [{ id := 1, state := initial.state, world := initial.world }] }

/-! ## Focused contracts -/

#guard print_id_ofs (fun _ => "main") (.xH) (POfs.zero) == " main"
#guard print_id_ofs (fun _ => "main") (.xH) (POfs.repr (-1)) == " main-1"
#guard print_eventval (fun _ => "main") (.EVlong (I64.repr 7)) == "7LL"
#guard print_event (fun _ => "main")
    (.Event_annot "hello" [.EVint (I32.repr 1)]) == "annotation \"hello\" 1"
#guard print_event (fun _ => "main")
    (.Event_vload .Mint8unsigned (.xH) (POfs.repr (-1)) (.EVint (I32.repr 0))) ==
      "volatile load int8u[&main-1] -> 0"
#guard
  let function : Csyntax.function :=
    { fn_return := .Tvoid
      fn_callconv := cc_default
      fn_params := []
      fn_vars := []
      fn_body := .Sskip }
  match Ctypes.make_program []
      [(.xH, .Gfun (.Internal function))] [.xH] .xH with
  | .error _ => false
  | .ok sourceProgram =>
      let ge := Csem.globalenv sourceProgram
      let context : RenderContext :=
        { atom := fun id => if id = .xH then "main" else "local"
          program := sourceProgram
          ge := ge }
      let environment : Csem.env :=
        PTree.set (.xO .xH) (.xH, .Tvoid)
          (PTree.empty (Block × Ctypes.type))
      let state : Csem.state :=
        .ExprState function
          (.Eval (.Vptr .xH (POfs.repr 4)) .Tvoid)
          .Kstop environment Mem.empty
      render_state context state ==
        "in function main, expression <ptr local+4>"
#guard
  match Ctypes.make_program (F := Csyntax.function) [] [] [] .xH with
  | .error _ => false
  | .ok sourceProgram =>
      let context : RenderContext :=
        { atom := fun _ => "main"
          program := sourceProgram
          ge :=
            { genv_genv := Genv.empty_genv []
              genv_cenv := PTree.empty Ctypes.composite } }
      let point : PresentationPoint := { time := 3, stateId := none }
      let state : Csem.state :=
        .Returnstate (.Vint (I32.repr 7)) .Kstop Mem.empty
      render_presentation 2 context
          [.state point state (world context.ge Mem.empty),
           .selectedTransition point 0 "red"] ==
        "Time 3: returning 7\n--[red]-->\n"
#guard
  match Ctypes.make_program (F := Csyntax.function) [] [] [] .xH with
  | .error _ => false
  | .ok sourceProgram =>
      let context : RenderContext :=
        { atom := fun _ => "main"
          program := sourceProgram
          ge :=
            { genv_genv := Genv.empty_genv []
              genv_cenv := PTree.empty Ctypes.composite } }
      render_presentation_event 2 context
          (.allTransition { time := 4, stateId := some 2 } "step" 1) ==
        "Transition state 4.2 --[step]--> state 5.1\n"
#guard
  match Ctypes.make_program (F := Csyntax.function) [] [] [] .xH with
  | .error _ => false
  | .ok sourceProgram =>
      let context : RenderContext :=
        { atom := fun _ => "main"
          program := sourceProgram
          ge :=
            { genv_genv := Genv.empty_genv []
              genv_cenv := PTree.empty Ctypes.composite } }
      let point : PresentationPoint := { time := 5, stateId := none }
      let event : PresentationEvent :=
        .observable point (.Event_annot "guard" [.EVint (I32.repr 1)])
      render_presentation_event 0 context event == "" &&
        render_presentation_event 1 context event ==
          "Time 5: observable event: annotation \"guard\" 1\n"
#guard
  match Ctypes.make_program (F := Csyntax.function) [] [] [] .xH with
  | .error _ => false
  | .ok sourceProgram =>
      let context : RenderContext :=
        { atom := fun _ => "main"
          program := sourceProgram
          ge :=
            { genv_genv := Genv.empty_genv []
              genv_cenv := PTree.empty Ctypes.composite } }
      let point : PresentationPoint := { time := 6, stateId := none }
      let state : Csem.state := .Returnstate .Vundef .Kstop Mem.empty
      render_presentation_event 0 context
          (.stuck point state (world context.ge Mem.empty) []) ==
        "Stuck state: returning <undef>\nERROR: Undefined behavior\n"
#guard diagnosticBreak 0 "header" (repeatChar 'x' 71) ==
  "header " ++ repeatChar 'x' 71
#guard diagnosticBreak 24 "header" (repeatChar 'x' 71) ==
  "header\n" ++ repeatChar ' ' 26 ++ repeatChar 'x' 71
#guard
  let point : PresentationPoint := { time := 0, stateId := none }
  let column := presentation_column_after 0 (.callback point "first\nsecond\n")
    "first\nsecond\n"
  column == 13 &&
    presentation_column_after column (.terminated point I32.zero) "" == 13 &&
    presentation_column_after column (.terminated point I32.zero) "terminated\n" == 0
#guard extract_string_with 3 (fun ofs =>
    if ofs = 10 then some 'H'.toNat
    else if ofs = 11 then some 'i'.toNat
    else if ofs = 12 then some 0
    else none) 10 == some "Hi"
#guard extract_string_with 2 (fun ofs =>
    if ofs = 10 then some 'H'.toNat
    else if ofs = 11 then some 'i'.toNat
    else if ofs = 12 then some 0
    else none) 10 == none
#guard extract_string_with 2 (fun ofs => if ofs = 0 then some 256 else some 0) 0 == none
#guard match parse_printf_conversion "08llx!".toList with
  | some (spec, ['!']) =>
      spec.flags = ['0'] && spec.width = some 8 && spec.precision = none &&
        spec.length = "ll" && spec.conversion = 'x'
  | _ => false
#guard do_printf 8 Mem.empty "%+05d %#x %% %c"
    [.Vint (I32.repr 7), .Vint (I32.repr 42), .Vint (I32.repr 65)] ==
      "+0007 0x2a % A"
-- A character of the output is one byte: U+00E9 stands for the byte 0xE9,
-- and the two bytes of "é" in UTF-8 are two characters. (This guard once
-- expected 2 for the single character, which made `printf` count and print
-- every byte from 128 on twice; `ccomp -interp` does not.)
#guard printfReturnValue (do_printf 8 Mem.empty "é" []) == I32.repr 1
#guard printfReturnValue (do_printf 8 Mem.empty "\u00c3\u00a9" []) == I32.repr 2
#guard do_printf 8 Mem.empty "%08X" [.Vint (I32.repr 42)] == "0000002A"
#guard do_printf 8 Mem.empty "%d:%d" [.Vint (I32.repr 1)] ==
  "1:<missing argument>"
#guard do_printf 8 Mem.empty "%lld" [.Vint (I32.repr 1)] ==
  "<long long argument expected"
#guard do_printf 8 Mem.empty "%f" [.Vint (I32.repr 1)] ==
  "<float argument expected"
#guard do_printf 8 Mem.empty "%.0f %.0f"
    [.Vfloat (Float.of_bits 0x4004000000000000#64),
     .Vfloat (Float.of_bits 0x400C000000000000#64)] == "2 4"
#guard do_printf 8 Mem.empty "%+08.2f %-#10.0f"
    [.Vfloat (Float.of_bits 0x3FF8000000000000#64),
     .Vfloat (Float.of_bits 0x3FF8000000000000#64)] == "+0001.50 2.        "
#guard do_printf 8 Mem.empty "%#.0f"
    [.Vfloat (Float.of_bits 0x8000000000000000#64)] == "-0."
#guard do_printf 8 Mem.empty "%.0e %#.0E"
    [.Vfloat (Float.of_bits 0x3FF8000000000000#64),
     .Vfloat (Float.of_bits 0x3FF8000000000000#64)] == "2e+00 2.E+00"
#guard do_printf 8 Mem.empty "%.6e"
    [.Vfloat (Float.of_bits 0x0000000000000001#64)] == "4.940656e-324"
#guard do_printf 8 Mem.empty "%#.6g %+.10G"
    [.Vfloat (Float.of_bits 0x3FF8000000000000#64),
     .Vfloat (Float.of_bits 0x3FF8000000000000#64)] == "1.50000 +1.5"
#guard do_printf 8 Mem.empty "%+010.4G"
    [.Vfloat (Float.of_bits 0x3FF8000000000000#64)] == "+0000001.5"
#guard do_printf 8 Mem.empty "%.4g"
    [.Vfloat (Float.of_bits 0x40C387C000000000#64)] == "1e+04"
#guard do_printf 8 Mem.empty "%+08f % 08E"
    [.Vfloat (Float.of_bits 0x7FF0000000000000#64),
     .Vfloat (Float.of_bits 0xFFF8000000000001#64)] == "    +inf     -NAN"
#guard do_printf 8 Mem.empty "%a %.0a %#a"
    [.Vfloat (Float.of_bits 0x3FF8000000000000#64),
     .Vfloat (Float.of_bits 0x3FF8000000000000#64),
     .Vfloat (Float.of_bits 0x3FF0000000000000#64)] ==
      "0x1.8p+0 0x2p+0 0x1.p+0"
#guard do_printf 8 Mem.empty "%.1a %.1a"
    [.Vfloat (Float.of_bits 0x3FF0800000000000#64),
     .Vfloat (Float.of_bits 0x3FF1800000000000#64)] == "0x1.0p+0 0x1.2p+0"
#guard do_printf 8 Mem.empty "%a %.0a %.14a"
    [.Vfloat (Float.of_bits 0x000FFFFFFFFFFFFF#64),
     .Vfloat (Float.of_bits 0x000FFFFFFFFFFFFF#64),
     .Vfloat (Float.of_bits 0x000FFFFFFFFFFFFF#64)] ==
      "0x0.fffffffffffffp-1022 0x1p-1022 0x0.fffffffffffff0p-1022"
#guard do_printf 8 Mem.empty "%+020a"
    [.Vfloat (Float.of_bits 0x3FF8000000000000#64)] == "+0x000000000001.8p+0"
#guard do_printf 8 Mem.empty "%lf %Lf %A"
    [.Vfloat (Float.of_bits 0x3FF0000000000000#64),
     .Vfloat (Float.of_bits 0x3FF0000000000000#64),
     .Vfloat (Float.of_bits 0x3FF0000000000000#64)] ==
      "1.000000 <unrecognized format> <unrecognized format>"
#guard do_printf 8 Mem.empty "%20p" [.Vptr .xH POfs.zero] == "<1+0>"
#guard (convert_external_args
    ({ genv_genv := Genv.empty_genv [],
       genv_cenv := PTree.empty Ctypes.composite } : Csem.genv)
    [] []) == some []
#guard
  let function : Csyntax.function :=
    { fn_return := .Tvoid
      fn_callconv := cc_default
      fn_params := []
      fn_vars := []
      fn_body := .Sskip }
  let environment : Csem.env := PTree.empty (Block × Ctypes.type)
  let expression := some_expr
  let statement : Csyntax.statement := .Sskip
  [rank_cont .Kstop,
   rank_cont (.Kdo .Kstop),
   rank_cont (.Kseq statement .Kstop),
   rank_cont (.Kifthenelse statement statement .Kstop),
   rank_cont (.Kwhile1 expression statement .Kstop),
   rank_cont (.Kwhile2 expression statement .Kstop),
   rank_cont (.Kdowhile1 expression statement .Kstop),
   rank_cont (.Kdowhile2 expression statement .Kstop),
   rank_cont (.Kfor2 expression statement statement .Kstop),
   rank_cont (.Kfor3 expression statement statement .Kstop),
   rank_cont (.Kfor4 expression statement statement .Kstop),
   rank_cont (.Kswitch1 .LSnil .Kstop),
   rank_cont (.Kswitch2 .Kstop),
   rank_cont (.Kreturn .Kstop),
   rank_cont (.Kcall function environment (fun value => value) .Tvoid .Kstop)] ==
    List.range 15
#guard
  let function : Csyntax.function :=
    { fn_return := .Tvoid
      fn_callconv := cc_default
      fn_params := []
      fn_vars := []
      fn_body := .Sskip }
  let environment : Csem.env := PTree.empty (Block × Ctypes.type)
  compare_cont
      (.Kcall function environment (fun value => value) .Tvoid .Kstop)
      (.Kcall function environment (fun _ => some_expr) .Tvoid .Kstop) == .eq
#guard
  compare_cont (.Kswitch2 (.Kdo .Kstop))
      (.Kswitch2 (.Kreturn .Kstop)) == .eq
#guard
  let (allocated, block) := Mem.alloc Mem.empty 0 1
  match Mem.store .Mint8unsigned allocated block 0 (.Vint (I32.repr 0)),
      Mem.store .Mint8unsigned allocated block 0 (.Vint (I32.repr 1)) with
  | some zeros, some ones =>
      compare_mem zeros ones == .lt && compare_mem ones zeros == .gt
  | _, _ => false
#guard
  let (allocated, block) := Mem.alloc Mem.empty 0 1
  match Mem.drop_perm allocated block 0 1 .Readable with
  | some readOnly =>
      compare_mem allocated readOnly == .eq &&
      compare_state (.Returnstate .Vundef .Kstop allocated)
        (.Returnstate .Vundef .Kstop readOnly) == .eq
  | none => false
#guard
  let (allocated, _) := Mem.alloc Mem.empty 0 0
  compare_state (.Returnstate .Vundef .Kstop Mem.empty)
      (.Returnstate .Vundef .Kstop allocated) == .lt
#guard
  let ge : Csem.genv :=
    { genv_genv := Genv.empty_genv []
      genv_cenv := PTree.empty Ctypes.composite }
  let firstWorld := world ge Mem.empty
  let laterWorld : World :=
    { firstWorld with
      history := [.syscall "later" [] (.EVint I32.zero)] }
  let duplicateState : Csem.state :=
    .Returnstate .Vundef (.Kswitch2 (.Kreturn .Kstop)) Mem.empty
  let firstState : Csem.state :=
    .Returnstate .Vundef (.Kswitch2 .Kstop) Mem.empty
  let secondState : Csem.state :=
    .Returnstate (.Vint I32.zero) .Kstop Mem.empty
  let steps : List Successor :=
    [{ rule := "first", trace := [], state := firstState, world := firstWorld },
     { rule := "duplicate", trace := [], state := duplicateState, world := laterWorld },
     { rule := "second", trace := [], state := secondState, world := laterWorld }]
  let initial : DeduplicatingAdvanceAcc :=
    { nextRev := []
      transitionsRev := []
      terminatedRev := []
      stuckRev := []
      callbackOutputsRev := []
      outputRev := []
      nextId := 1 }
  let result := addOcamlComparedSuccessors 3 7 steps initial
  match result.nextRev.reverse, result.transitionsRev.reverse with
  | [first, second], [firstTransition, duplicateTransition, secondTransition] =>
      first.id == 1 && first.world.history.isEmpty && second.id == 2 &&
      result.nextId == 3 &&
      firstTransition.time == 3 && firstTransition.sourceId == 7 &&
      firstTransition.rule == "first" && firstTransition.targetId == 1 &&
      duplicateTransition.rule == "duplicate" &&
      duplicateTransition.targetId == 1 &&
      secondTransition.rule == "second" && secondTransition.targetId == 2
  | _, _ => false
#guard
  let ge : Csem.genv :=
    { genv_genv := Genv.empty_genv []
      genv_cenv := PTree.empty Ctypes.composite }
  let signature : Signature := ⟨[], .Xint, cc_default⟩
  let callbacks : ExecutionCallbacks :=
    { external := fun _ _ _ _ _ _ =>
        { output := "printed before failure", result := none }
      inlineAsm := do_inline_assembly
      randomIndex := fun _ _ => 0 }
  let state : Csem.state :=
    .Callstate
      (.External (.EF_external "printf" signature) [] type_int32s cc_default)
      [] .Kstop Mem.empty
  let report := explore_one_fuel 1 .First ge callbacks state (world ge Mem.empty)
  report.capturedOutput == "printed before failure"
#guard
  let ge : Csem.genv :=
    { genv_genv := Genv.empty_genv []
      genv_cenv := PTree.empty Ctypes.composite }
  let callbacks : ExecutionCallbacks :=
    { external := fun _ _ _ _ _ _ => { output := "", result := none }
      inlineAsm := do_inline_assembly
      randomIndex := fun _ _ => 0 }
  let state : Csem.state :=
    .Returnstate (.Vint (I32.repr 7)) .Kstop Mem.empty
  let ordered :=
    explore_one_fuel_ordered 0 .First ge callbacks state (world ge Mem.empty)
  match ordered.report.status, ordered.presentation with
  | .terminated code,
      [.state statePoint _ _, .terminated terminationPoint eventCode] =>
      code == I32.repr 7 && eventCode == code &&
        statePoint.time == 0 && statePoint.stateId.isNone &&
        terminationPoint.time == 0 && terminationPoint.stateId.isNone
  | _, _ => false
#guard
  let ge : Csem.genv :=
    { genv_genv := Genv.empty_genv []
      genv_cenv := PTree.empty Ctypes.composite }
  let signature : Signature := ⟨[], .Xint, cc_default⟩
  let callbacks : ExecutionCallbacks :=
    { external := fun name _ _ _ _ _ => { output := name, result := none }
      inlineAsm := do_inline_assembly
      randomIndex := fun _ _ => 0 }
  let stuckState (name : String) : Csem.state :=
    .Callstate
      (.External (.EF_external name signature) [] type_int32s cc_default)
      [] .Kstop Mem.empty
  let initialWorld := world ge Mem.empty
  let report := explore_all_fuel_ocaml_early 1 ge callbacks
    [{ id := 1, state := stuckState "first", world := initialWorld },
     { id := 2, state := stuckState "after-stuck", world := initialWorld }]
  match report.status, report.stuck, report.callbackOutputs, report.presentation with
  | .stuck, some stuck, [callback],
      [.state firstPoint _ _, .state secondPoint _ _,
       .callback callbackPoint "first", .stuck stuckPoint _ _ _] =>
      report.capturedOutput == "first" && report.transitions.isEmpty &&
        report.frontier.isEmpty && stuck.stateId == 1 && callback.stateId == 1 &&
        callback.output == "first" && firstPoint.stateId == some 1 &&
        secondPoint.stateId == some 2 && callbackPoint.stateId == some 1 &&
        stuckPoint.stateId == some 1
  | _, _, _, _ => false
private def builtinCaptureGuard (shortCircuit : Bool) : String :=
  let environment : Csem.genv :=
    { genv_genv := Genv.empty_genv []
      genv_cenv := PTree.empty Ctypes.composite }
  let signature : Signature := ⟨[], .Xint, cc_default⟩
  let call (name : String) : Csyntax.expr :=
    .Ebuiltin (.EF_external name signature) [] .Enil type_int32s
  let expression := if shortCircuit then
      Csyntax.expr.Eseqand (.Eval (.Vint I32.zero) type_int32s) (call "skipped") type_int32s
    else Csyntax.expr.Ebinop .Oadd (call "first") (call "second") type_int32s
  expressionCallbackOutput environment
    (fun name _ _ _ _ _ => { output := name, result := none })
    (world environment Mem.empty) Mem.empty (diagnosticExprFuel expression) .RV expression

#guard builtinCaptureGuard false == "firstsecond"
#guard builtinCaptureGuard true == ""

end Interp
end LCC
