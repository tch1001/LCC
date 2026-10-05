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
  let leader :=
    if !spec.flags.contains '#' || value = 0 then ""
    else match spec.conversion with
      | 'o' => "0"
      | 'x' => "0x"
      | 'X' => "0X"
      | _ => ""
  applyNumericWidth spec "" leader (conversionDigits spec base upper value)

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

/-- Pure implementation of `Interp.ml`'s `do_external_function`.

    Only `printf` is intercepted, exactly as in the source interpreter.  The
    returned `output` is for the IO driver; `trace`, `value`, and `memory`
    provide the executable semantic result. -/
def emulate_external_function (maxStringBytes : Nat) (id : String)
    (sg : Signature) (ge : Senv.T) (w : World) (args : List Val) (m : Mem) :
    Option ExternalCallResult :=
  match id, args with
  | "printf", .Vptr blk ofs :: rest => do
      let format ← extract_string maxStringBytes m blk ofs
      let output := do_printf maxStringBytes m format rest
      let result := I32.repr (output.toList.length : Int)
      let eventArgs ← convert_external_args_senv ge args sg.sig_args
      some
        { output := output
          world := w
          trace := [.Event_syscall id eventArgs (.EVint result)]
          value := .Vint result
          memory := m }
  | _, _ => none

/-- Semantic projection of `emulate_external_function`, ready to pass to
    `Cexec.do_step`.  An IO-level interpreter should call the pure emulator
    when it also needs to emit `ExternalCallResult.output`. -/
def do_external_function (maxStringBytes : Nat) : Cexec.ExternalRunner :=
  fun id sg ge w args m => do
    let result ← emulate_external_function maxStringBytes id sg ge w args m
    some (result.world, result.trace, result.value, result.memory)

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

/-- Explore every successor for a bounded number of rounds.

    CompCert's OCaml `All` mode deduplicates states with a structural map and
    runs until the frontier is empty.  `Csem.state` intentionally has no
    executable equality (its memory contains proof-carrying fields), so this
    Lean boundary keeps all successors and makes the round bound explicit.
    It therefore never silently identifies distinct states: callers can use
    the returned IDs and transitions to perform a separately verified
    deduplication once a target-specific state comparator is supplied. -/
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

/-! ## Focused contracts -/

#guard print_id_ofs (fun _ => "main") (.xH) (POfs.zero) == " main"
#guard print_id_ofs (fun _ => "main") (.xH) (POfs.repr (-1)) == " main-1"
#guard print_eventval (fun _ => "main") (.EVlong (I64.repr 7)) == "7LL"
#guard print_event (fun _ => "main")
    (.Event_annot "hello" [.EVint (I32.repr 1)]) == "annotation \"hello\" 1"
#guard print_event (fun _ => "main")
    (.Event_vload .Mint8unsigned (.xH) (POfs.repr (-1)) (.EVint (I32.repr 0))) ==
      "volatile load int8u[&main-1] -> 0"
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
end Interp
end LCC
