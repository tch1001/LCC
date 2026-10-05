/-
  LCC — Lean C Compiler
  Standalone port of `backend/AisAnnot.ml` and `backend/AisAnnot.mli`.

  The OCaml source uses a mutable annotation list, `Str` regular expressions,
  exceptions, diagnostics, and `Printf`.  This module keeps the CompCert
  names, but makes each of those boundaries explicit:

  * `split_ais_params` is a total scanner for the four source delimiters;
  * rendering returns a `RenderResult`, including an optional error and the
    diagnostics that would have been emitted;
  * `State` replaces `ais_annot_list` and is threaded by `add_ais_annot` and
    `get_ais_annots`;
  * validation returns diagnostics and its used-parameter bitmap instead of
    writing to the global diagnostic stream.

  Source of truth: `/home/degen2/lcc/backend/AisAnnot.ml` and `.mli`.
-/
import LCC.Common.AST
import LCC.Common.Memdata
import LCC.Cparser.Cutil

namespace LCC
namespace AisAnnot

open LCC.C
open LCC.Cparser

/-! ## Fragments and explicit failures -/

/-- `AisAnnot.t`: the fragments consumed by the assembler/JSON writers. -/
inductive t : Type where
  | Label (lbl : Int)
  | String (s : String)
  | Symbol (id : Ident)
  deriving DecidableEq, Repr

/-- Severity of a diagnostic produced by this standalone module. -/
inductive DiagnosticSeverity : Type where
  | Warning
  | Error
  deriving DecidableEq, Repr

/-- The AisAnnot-specific diagnostic categories. -/
inductive DiagnosticKind : Type where
  | Wrong_ais_parameter
  | Unused_ais_parameter
  | Unknown_ais_parameter
  | Floating_point_parameter
  | Volatile_parameter
  | Unsupported_float_argument
  | Unsupported_single_argument
  deriving DecidableEq, Repr

/-- A pure diagnostic record replacing `Diagnostics.warning`/`error`. -/
structure Diagnostic : Type where
  severity : DiagnosticSeverity
  kind : DiagnosticKind
  loc : C.location
  message : String
  deriving Repr

/-- Errors that the OCaml implementation represented by `Bad_parameter`,
    `List.nth` failure, or an assertion. -/
inductive RenderError : Type where
  | Bad_lvalue (parameter : String)
  | Missing_parameter (parameter : String)
  | Malformed_parameter (parameter : String)
  | Unsupported_float
  | Unsupported_single
  deriving DecidableEq, Repr

/-- Result of a pure annotation rendering operation.

    `value = none` iff `error` is present.  Diagnostics are kept separately so
    callers can choose whether to display, accumulate, or ignore warnings. -/
structure RenderResult (α : Type) : Type where
  value : Option α
  error : Option RenderError
  diagnostics : List Diagnostic
  deriving Repr

def success {α : Type} (value : α) : RenderResult α :=
  { value := some value, error := none, diagnostics := [] }

def failure {α : Type} (err : RenderError) (diagnostics : List Diagnostic := []) :
    RenderResult α :=
  { value := none, error := some err, diagnostics := diagnostics }

def no_loc : C.location := ("", -1)

/-! ## Total source-location parsing -/

private def chars_before_newline : List Char → Option (List Char)
  | [] => none
  | '\n' :: _ => some []
  | c :: rest =>
      match chars_before_newline rest with
      | some before => some (c :: before)
      | none => none

private def take_until_space : List Char → List Char × List Char
  | [] => ([], [])
  | ' ' :: rest => ([], ' ' :: rest)
  | c :: rest =>
      let (taken, remaining) := take_until_space rest
      (c :: taken, remaining)

private def parse_location_header (header : String) : Option C.location :=
  if !header.startsWith "# file:" then
    none
  else
    let body := header.drop 7
    let (fileChars, afterFile) := take_until_space body.toString.toList
    let rest := String.ofList afterFile
    if !rest.startsWith " line:" then
      none
    else
      let lineText := rest.drop 6
      let (lineChars, _) := take_until_space lineText.toString.toList
      match (String.ofList lineChars).toInt? with
      | some line => some (String.ofList fileChars, line)
      | none => none

/-- Parse the location header used by `ais_annot_txt` warnings.

    The result is `("", -1)` when the text has no parseable first line,
    matching `Diagnostics.no_loc`. -/
def loc_of_txt (txt : String) : C.location :=
  match chars_before_newline txt.toList with
  | none => no_loc
  | some before => (parse_location_header (String.ofList before)).getD no_loc

/-! ## Placeholder scanner -/

/-- `Str.Text`/`Str.Delim`, represented without exceptions. -/
private abbrev Fragment := Sum String String

private def flush_text (textRev : List Char) (acc : List Fragment) : List Fragment :=
  match textRev with
  | [] => acc
  | _ => .inl (String.ofList textRev.reverse) :: acc

private def is_ascii_digit (c : Char) : Bool :=
  48 ≤ c.toNat && c.toNat ≤ 57

private def take_digits : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | c :: rest, acc =>
      if is_ascii_digit c then take_digits rest (c :: acc)
      else (acc.reverse, c :: rest)

/-- Split exactly the delimiters matched by
    `Str.regexp "%%\\|%[el][0-9]+\\|%here\\|\007"`.

    A percent sequence that does not match one of those alternatives remains
    ordinary text, just as `Str.full_split` does. -/
def split_ais_params (s : String) : List Fragment :=
  let rec go : Nat → List Char → List Char → List Fragment → List Fragment
    | _, [], textRev, acc => (flush_text textRev acc).reverse
    | 0, _, textRev, acc => (flush_text textRev acc).reverse
    | fuel + 1, '%' :: '%' :: rest, textRev, acc =>
        go fuel rest [] (.inr "%%" :: flush_text textRev acc)
    | fuel + 1, '%' :: 'h' :: 'e' :: 'r' :: 'e' :: rest, textRev, acc =>
        go fuel rest [] (.inr "%here" :: flush_text textRev acc)
    | fuel + 1, '%' :: typ :: rest, textRev, acc =>
        if typ = 'e' || typ = 'l' then
          let (digits, remaining) := take_digits rest []
          match digits with
          | [] => go fuel (typ :: rest) ('%' :: textRev) acc
          | _ =>
              let token := String.ofList ('%' :: typ :: digits)
              go fuel remaining [] (.inr token :: flush_text textRev acc)
        else
          go fuel (typ :: rest) ('%' :: textRev) acc
    | fuel + 1, '\x07' :: rest, textRev, acc =>
        go fuel rest [] (.inr "\x07" :: flush_text textRev acc)
    | fuel + 1, c :: rest, textRev, acc => go fuel rest (c :: textRev) acc
  go s.toList.length s.toList [] []

private def parameter_info (s : String) : Option (Char × Nat) :=
  match s.toList with
  | '%' :: typ :: digits =>
      if typ = 'e' || typ = 'l' then
        match (String.ofList digits).toNat? with
        | some n => some (typ, n)
        | none => none
      else none
  | _ => none

private def parameter_at : List α → Nat → Option α
  | _, 0 => none
  | [], _ + 1 => none
  | x :: _, 1 => some x
  | _ :: rest, n + 2 => parameter_at rest (n + 1)

/-! ## Expression/lvalue rendering -/

def offset (ofs : Ptrofs) : String :=
  -- OCaml uses `camlint_of_coqint` and `%ld` here, so even on the 64-bit
  -- target AIS offsets are formatted from the low 32 bits.
  let signedOfs := I32.signed (BitVec.setWidth 32 ofs)
  if signedOfs = 0 then "" else s!" + {signedOfs}"

def size_chunk (c : MemoryChunk) : String := toString (LCC.size_chunk c)

def addr_global (id : Ident) (ofs : Ptrofs) : List t :=
  [.String "(", .Symbol id, .String s!"{offset ofs})"]

def combine (mid : String) (arg1 arg2 : List t) : List t :=
  [.String "("] ++ arg1 ++ [.String mid] ++ arg2 ++ [.String ")"]

/-- `true` exactly for the builtin argument forms rejected by `%lN`. -/
def bad_lval_arg {A : Type} : BuiltinArg A → Bool
  | .BA_int _
  | .BA_long _
  | .BA_addrstack _
  | .BA_addrglobal _ _
  | .BA_splitlong _ _
  | .BA_addptr _ _ => true
  | _ => false

/-- Total counterpart of the OCaml `warn_lval_arg` exception helper. -/
def warn_lval_arg {A : Type} (parameter : String) (arg : BuiltinArg A) :
    Except RenderError Unit :=
  match arg with
  | .BA_int _ | .BA_long _ | .BA_addrstack _ | .BA_addrglobal _ _
  | .BA_splitlong _ _ | .BA_addptr _ _ => .error (.Bad_lvalue parameter)
  | .BA_float _ => .error .Unsupported_float
  | .BA_single _ => .error .Unsupported_single
  | .BA _ | .BA_loadstack _ _ | .BA_loadglobal _ _ _ => .ok ()

/-- Render one builtin argument as an Ais expression.

    This is generic in the register type, as in the OCaml `('a -> string)`
    interface.  The two OCaml `assert false` cases are explicit failures. -/
def ais_expr_arg {A : Type} (preg_string : A → String) (sp_reg_name : String) :
    BuiltinArg A → Except RenderError (List t)
  | .BA x => .ok [.String s!"reg(\"{preg_string x}\")"]
  | .BA_int n => .ok [.String (toString (I32.signed n))]
  | .BA_long n => .ok [.String (toString (I64.signed n))]
  | .BA_float _ => .error .Unsupported_float
  | .BA_single _ => .error .Unsupported_single
  | .BA_loadstack chunk ofs =>
      .ok [.String s!"mem(reg(\"{sp_reg_name}\"){offset ofs}, {size_chunk chunk})"]
  | .BA_addrstack ofs =>
      .ok [.String s!"(reg(\"{sp_reg_name}\"){offset ofs})"]
  | .BA_loadglobal chunk id ofs =>
      .ok [.String "mem(", .Symbol id,
        .String s!"{offset ofs}, {size_chunk chunk})"]
  | .BA_addrglobal id ofs => .ok (addr_global id ofs)
  | .BA_splitlong hi lo => do
      let hi' ← ais_expr_arg preg_string sp_reg_name hi
      let lo' ← ais_expr_arg preg_string sp_reg_name lo
      .ok (combine " + " (combine " * " hi' [.String "0x100000000"]) lo')
  | .BA_addptr a1 a2 => do
      let a1' ← ais_expr_arg preg_string sp_reg_name a1
      let a2' ← ais_expr_arg preg_string sp_reg_name a2
      .ok (combine " + " a1' a2')

private def render_fragment {A : Type} (lbl : Int)
    (preg_string : A → String) (sp_reg_name : String)
    (args : List (BuiltinArg A)) : Fragment → Except RenderError (List t)
  | .inl s => .ok [.String s]
  | .inr "%here" => .ok [.Label lbl]
  | .inr "%%" => .ok [.String "%"]
  | .inr "\x07" => .ok [.String "\x07\x00"]
  | .inr parameter =>
      match parameter_info parameter with
      | none => .error (.Malformed_parameter parameter)
      | some (typ, n) =>
          match parameter_at args n with
          | none => .error (.Missing_parameter parameter)
          | some arg => do
              if typ = 'l' then
                let _ ← warn_lval_arg parameter arg
                ais_expr_arg preg_string sp_reg_name arg
              else
                ais_expr_arg preg_string sp_reg_name arg

private def render_fragments {A : Type} (lbl : Int)
    (preg_string : A → String) (sp_reg_name : String)
    (args : List (BuiltinArg A)) : List Fragment → Except RenderError (List t)
  | [] => .ok []
  | fragment :: rest => do
      let head ← render_fragment lbl preg_string sp_reg_name args fragment
      let tail ← render_fragments lbl preg_string sp_reg_name args rest
      .ok (head ++ tail)

private def merge_forward : List t → List t
  | [] => []
  | head :: rest =>
      let mergedRest := merge_forward rest
      match head, mergedRest with
      | .String s1, .String s2 :: tail => .String (s1 ++ s2) :: tail
      | _, _ => head :: mergedRest

/-- The source helper accumulates in reverse order.  Keeping that shape makes
    the relationship with CompCert's implementation apparent. -/
def merge (acc : List t) (fragments : List t) : List t :=
  (merge_forward fragments).reverse ++ acc

private def normalize (fragments : List t) : List t :=
  match merge [] fragments with
  | [] => []
  | .String s :: rest => (.String (s ++ "\n") :: rest).reverse
  | rest => (.String "\n" :: rest).reverse

private def diagnostic_for_render_error (loc : C.location) :
    RenderError → Diagnostic
  | .Bad_lvalue parameter =>
      { severity := .Warning, kind := .Wrong_ais_parameter, loc,
        message := s!"wrong ais parameter: expected register or memory cell for parameter '{parameter}', skipping generation of ais annotation" }
  | .Missing_parameter parameter =>
      { severity := .Warning, kind := .Wrong_ais_parameter, loc,
        message := s!"wrong ais parameter: missing argument for parameter '{parameter}', skipping generation of ais annotation" }
  | .Malformed_parameter parameter =>
      { severity := .Warning, kind := .Wrong_ais_parameter, loc,
        message := s!"wrong ais parameter: malformed parameter '{parameter}', skipping generation of ais annotation" }
  | .Unsupported_float =>
      { severity := .Error, kind := .Unsupported_float_argument, loc,
        message := "floating-point builtin arguments are not supported in ais annotations" }
  | .Unsupported_single =>
      { severity := .Error, kind := .Unsupported_single_argument, loc,
        message := "single-precision builtin arguments are not supported in ais annotations" }

/-- Render and normalize an annotation template.

    `warn` controls whether the source's warning for a rejected annotation is
    included.  The explicit `error` field is populated in either mode. -/
def ais_annot_txt {A : Type} (warn : Bool) (lbl : Int)
    (preg_string : A → String) (sp_reg_name txt : String)
    (args : List (BuiltinArg A)) : RenderResult (List t) :=
  match render_fragments lbl preg_string sp_reg_name args (split_ais_params txt) with
  | .ok fragments => success (normalize fragments)
  | .error err =>
      let diagnostics := if warn then [diagnostic_for_render_error (loc_of_txt txt) err] else []
      failure err diagnostics

/-! ## JSON fragment conversion -/

private def escape_json_fragment (s : String) : String :=
  s.foldl (fun acc c =>
    let esc := if c = '\\' || c = '"' then "\\" else ""
    acc ++ esc ++ c.toString) ""

def to_json_fragment : t → t
  | .Label _ => .String "%here"
  | .String s => .String (escape_json_fragment s)
  | .Symbol id => .Symbol id

/-- JSON-ready Ais fragments, with `%here` restored for labels. -/
def json_ais_annot {A : Type} (preg_string : A → String) (sp_reg_name txt : String)
    (args : List (BuiltinArg A)) : RenderResult (List t) :=
  let rendered := ais_annot_txt false 0 preg_string sp_reg_name txt args
  match rendered.value, rendered.error with
  | some fragments, none =>
      { value := some (fragments.map to_json_fragment), error := none,
        diagnostics := rendered.diagnostics }
  | _, some err => failure err rendered.diagnostics
  | _, none => failure (.Malformed_parameter "internal annotation result") rendered.diagnostics

/-! ## Explicit annotation accumulation state -/

/-- Replacement for OCaml's `ais_annot_list` reference (newest first). -/
structure State : Type where
  ais_annot_list : List (List t) := []
  deriving Repr, Inhabited

structure AddResult : Type where
  state : State
  result : RenderResult Unit
  deriving Repr

/-- Add one rendered annotation and return the updated persistent state. -/
def add_ais_annot {A : Type} (state : State) (lbl : Int)
    (preg_string : A → String) (sp_reg_name txt : String)
    (args : List (BuiltinArg A)) : AddResult :=
  let rendered := ais_annot_txt true lbl preg_string sp_reg_name txt args
  match rendered.value with
  | some fragments =>
      if fragments.isEmpty then
        { state := state
          result := { value := some (), error := none, diagnostics := rendered.diagnostics } }
      else
        { state := { state with ais_annot_list := fragments :: state.ais_annot_list }
          result := { value := some (), error := none, diagnostics := rendered.diagnostics } }
  | none =>
      { state := state
        result := { value := none, error := rendered.error, diagnostics := rendered.diagnostics } }

/-- Return annotations in source order and clear the persistent state. -/
def get_ais_annots (state : State) : State × List (List t) :=
  ({ state with ais_annot_list := [] }, state.ais_annot_list.reverse)

/-! ## Validation against the C front-end -/

structure ValidationResult : Type where
  used_parameters : List Bool
  diagnostics : List Diagnostic
  deriving Repr

private def mark_used : List Bool → Nat → List Bool
  | [], _ => []
  | _ :: rest, 0 => true :: rest
  | bit :: rest, n + 1 => bit :: mark_used rest n

private def validation_error (kind : DiagnosticKind) (loc : C.location)
    (message : String) : Diagnostic :=
  { severity := .Error, kind, loc, message }

private def validation_warning (kind : DiagnosticKind) (loc : C.location)
    (message : String) : Diagnostic :=
  { severity := .Warning, kind, loc, message }

private def validate_fragments (env : Env.t) (loc : C.location)
    (args : List C.exp) : List Fragment → List Bool → List Diagnostic →
      List Bool × List Diagnostic
  | [], used, diagnostics => (used, diagnostics)
  | fragment :: rest, used, diagnostics =>
      let (used', diagnostics') :=
        match fragment with
        | .inl _ => (used, diagnostics)
        | .inr "%here" | .inr "%%" | .inr "\x07" => (used, diagnostics)
        | .inr parameter =>
            match parameter_info parameter with
            | none =>
                (used, diagnostics ++ [validation_error .Unknown_ais_parameter loc
                  s!"unknown parameter '{parameter}'"])
            | some (_, n) =>
                match parameter_at args n with
                | none =>
                    (used, diagnostics ++ [validation_error .Unknown_ais_parameter loc
                      s!"unknown parameter '{parameter}'"])
                | some arg =>
                    let used := if n = 0 then used else mark_used used (n - 1)
                    if Cutil.is_float_type env arg.etyp then
                      (used, diagnostics ++ [validation_error .Floating_point_parameter loc
                        s!"floating point types for parameter '{parameter}' are not supported in ais annotations"])
                    else if Cutil.is_volatile_variable env arg then
                      let name :=
                        match arg.edesc with
                        | .EVar id => id.name
                        | _ => "<non-variable>"
                      (used, diagnostics ++ [validation_error .Volatile_parameter loc
                        s!"access to volatile variable '{name}' for parameter '{parameter}' is not supported in ais annotations"])
                    else
                      (used, diagnostics)
      validate_fragments env loc args rest used' diagnostics'

private def unused_warnings : C.location → Nat → List Bool → List Diagnostic
  | _, _, [] => []
  | loc, position, used :: rest =>
      let current :=
        if used then []
        else [validation_warning .Unused_ais_parameter loc
          s!"unused parameter {position} of ais annotation"]
      current ++ unused_warnings loc (position + 1) rest

/-- Validate recognized placeholders without mutating Cparser diagnostics.

    `Cutil.is_float_type` and `Cutil.is_volatile_variable` are the exact
    existing predicates used by the OCaml source; only their reporting
    boundary is replaced by the explicit result below. -/
def validate_ais_annot (env : Env.t) (loc : C.location) (txt : String)
    (args : List C.exp) : ValidationResult :=
  let initial := List.replicate args.length false
  let (used, diagnostics) := validate_fragments env loc args (split_ais_params txt) initial []
  { used_parameters := used
    diagnostics := diagnostics ++ unused_warnings loc 0 used }

/-! ## Small executable contract checks -/

#eval split_ais_params "a%%b%here%c%e1%d\x07"

#guard offset (0 : Ptrofs) = ""
#guard offset (0x00000000ffffffff : Ptrofs) = " + -1"
#guard offset (0x0000000100000001 : Ptrofs) = " + 1"
#guard (ais_expr_arg (fun (_ : Nat) => "r0") "sp" (.BA_int (0 : Int32))).isOk
#eval (json_ais_annot (fun (_ : Nat) => "r0") "sp" "x%here" []).value

end AisAnnot
end LCC
