/-
  LCC — Lean C Compiler
  Port of `cparser/Diagnostics.ml`/`.mli` — management of errors and
  warnings for the C front-end.  UNVERIFIED GLUE (CompCert has it in OCaml
  too).

  Deviations from the OCaml original:
  - OCaml keeps the error/warning counters, the active-warning lists and
    the `-W` option state in global `ref`s and prints to `stderr`.  Here all
    of that lives in a pure `DiagState`, and reporting functions run in the
    `Diag` monad (`StateT DiagState (Except Abort)`).  Messages are
    accumulated (in emission order) in `DiagState.messages` instead of being
    printed; `Message.render` produces the exact uncoloured text OCaml would
    print, while `Message.renderColor` reproduces its ANSI styling.
  - OCaml's `exception Abort` becomes the exception type of the monad.  It
    carries the `DiagState` at the time of the abort (so the messages
    emitted so far, including the fatal one, survive the `throw`).
  - OCaml's `format6` message arguments become a plain `String`; callers
    use `s!"..."` interpolation.
  - The command-line machinery (`warning_options`) is reduced to
    `process_option`, which interprets one option string.
  - `crash` (prints a backtrace and exits) has no counterpart.
-/
import LCC.Cparser.C

namespace LCC.Cparser.Diagnostics

open LCC.C (location)

/-! ## Warning categories -/

/-- OCaml `Diagnostics.warning_type`. -/
inductive warning_type : Type where
  | Unnamed                        -- warnings which cannot be turned off
  | Unknown_attribute              -- usage of unsupported/unknown attributes
  | Zero_length_array              -- gnu extension for zero length arrays
  | Celeven_extension              -- C11 features
  | Gnu_empty_struct               -- gnu extension for empty struct
  | Missing_declarations           -- declaration which do not declare anything
  | Constant_conversion            -- dangerous constant conversions
  | Int_conversion                 -- pointer <-> int conversions
  | Varargs                        -- promotable vararg argument
  | Implicit_function_declaration  -- deprecated implicit function declaration
  | Pointer_type_mismatch          -- pointer type mismatch in ?: operator
  | Compare_distinct_pointer_types -- comparison between different pointer types
  | Implicit_int                   -- implicit int parameter or return type
  | Main_return_type               -- wrong return type for main
  | Invalid_noreturn               -- noreturn function containing return
  | Return_type                    -- void return in non-void function
  | Literal_range                  -- literal ranges
  | Unknown_pragmas                -- unknown/unsupported pragma
  | CompCert_conformance           -- features that are not part of the CompCert C core language
  | Inline_asm_sdump               -- inline assembler used in combination of sdump
  | Unused_variable                -- unused local variables
  | Unused_parameter               -- unused function parameter
  | Wrong_ais_parameter            -- wrong parameter type for ais replacement
  | Unused_ais_parameter           -- unused builtin ais parameter
  | Ignored_attributes             -- attributes declarations after definition
  | Extern_after_definition        -- extern declaration after non-extern definition
  | Static_in_inline               -- static variable in non-static inline function
  | Flexible_array_extensions      -- usage of structs with flexible arrays in structs and arrays
  | Tentative_incomplete_static    -- static tentative definition with incomplete type
  | Reduced_alignment              -- alignment reduction
  | Non_linear_cond_expr           -- condition that cannot be linearized
  | Invalid_UTF8                   -- invalid UTF-8 encoding
  | Dollar_in_identifier           -- '$' sign in identifier
  | Unknown_warning                -- unknown warning in '-W' option
deriving Repr, DecidableEq, Ord, Hashable, Inhabited

/-- OCaml `Diagnostics.all_warnings`: every warning with its default
    status (`true` = active by default). -/
def all_warnings : List (warning_type × Bool) :=
  [ (.Unnamed, true),
    (.Unknown_attribute, true),
    (.Zero_length_array, false),
    (.Celeven_extension, false),
    (.Gnu_empty_struct, true),
    (.Missing_declarations, true),
    (.Constant_conversion, true),
    (.Int_conversion, true),
    (.Varargs, true),
    (.Implicit_function_declaration, true),
    (.Pointer_type_mismatch, true),
    (.Compare_distinct_pointer_types, true),
    (.Implicit_int, true),
    (.Main_return_type, true),
    (.Invalid_noreturn, true),
    (.Return_type, true),
    (.Literal_range, true),
    (.Unknown_pragmas, false),
    (.CompCert_conformance, false),
    (.Inline_asm_sdump, true),
    (.Unused_variable, false),
    (.Unused_parameter, false),
    (.Wrong_ais_parameter, true),
    (.Unused_ais_parameter, true),
    (.Ignored_attributes, true),
    (.Extern_after_definition, true),
    (.Static_in_inline, true),
    (.Flexible_array_extensions, false),
    (.Tentative_incomplete_static, false),
    (.Reduced_alignment, false),
    (.Non_linear_cond_expr, false),
    (.Invalid_UTF8, true),
    (.Dollar_in_identifier, false),
    (.Unknown_warning, true) ]

/-- OCaml `Diagnostics.string_of_warning`: the `-W` option name of a
    warning. -/
def string_of_warning : warning_type → String
  | .Unnamed => ""
  | .Unknown_attribute => "unknown-attributes"
  | .Zero_length_array => "zero-length-array"
  | .Celeven_extension => "c11-extensions"
  | .Gnu_empty_struct => "gnu-empty-struct"
  | .Missing_declarations => "missing-declarations"
  | .Constant_conversion => "constant-conversion"
  | .Int_conversion => "int-conversion"
  | .Varargs => "varargs"
  | .Implicit_function_declaration => "implicit-function-declaration"
  | .Pointer_type_mismatch => "pointer-type-mismatch"
  | .Compare_distinct_pointer_types => "compare-distinct-pointer-types"
  | .Implicit_int => "implicit-int"
  | .Main_return_type => "main-return-type"
  | .Invalid_noreturn => "invalid-noreturn"
  | .Return_type => "return-type"
  | .Literal_range => "literal-range"
  | .Unknown_pragmas => "unknown-pragmas"
  | .CompCert_conformance => "compcert-conformance"
  | .Inline_asm_sdump => "inline-asm-sdump"
  | .Unused_variable => "unused-variable"
  | .Unused_parameter => "unused-parameter"
  | .Wrong_ais_parameter => "wrong-ais-parameter"
  | .Unused_ais_parameter => "unused-ais-parameter"
  | .Ignored_attributes => "ignored-attributes"
  | .Extern_after_definition => "extern-after-definition"
  | .Static_in_inline => "static-in-inline"
  | .Flexible_array_extensions => "flexible-array-extensions"
  | .Tentative_incomplete_static => "tentative-incomplete-static"
  | .Reduced_alignment => "reduced-alignment"
  | .Non_linear_cond_expr => "non-linear-cond-expr"
  | .Invalid_UTF8 => "invalid-utf8"
  | .Dollar_in_identifier => "dollar-in-identifier-extension"
  | .Unknown_warning => "unknown-warning-option"

/-- Inverse of `string_of_warning` (used by `process_option`). -/
def warning_of_string (s : String) : Option warning_type :=
  (all_warnings.find? fun (w, _) => w != .Unnamed && string_of_warning w == s).map (·.1)

/-! ## Messages -/

/-- OCaml `Diagnostics.msg_class`. -/
inductive msg_class : Type where
  | WarningMsg
  | ErrorMsg
  | FatalErrorMsg
  | SuppressedMsg
deriving Repr, DecidableEq, Inhabited

/-- OCaml `Diagnostics.loc_format`: the `-fdiagnostics-format=` styles. -/
inductive loc_format : Type where
  | Default
  | MSVC
  | Vi
deriving Repr, DecidableEq, Inhabited

/-- One emitted diagnostic (what OCaml prints on `stderr`). -/
structure Message : Type where
  kind : msg_class
  loc : location
  /-- The `[-W...]` key, if any (`key_of_warning`). -/
  key : Option String
  text : String
  /-- `true` for output that OCaml writes outside the normal
      location/severity formatter, such as `fatal_error_raw` and error
      summaries. -/
  raw : Bool := false
deriving Repr, Inhabited

/-- OCaml `Diagnostics.no_loc`: location used for unknown locations. -/
def no_loc : location := ("", -1)

/-- OCaml `Diagnostics.file_loc f`: a location for the file `f` as a
    whole (line `-10`, printed without a line number). -/
def file_loc (file : String) : location := (file, -10)

/-- The text of OCaml `Diagnostics.pp_loc`, excluding its trailing space. -/
private def loc_text (fmt : loc_format) : location → String
  | (filename, lineno) =>
    let lineno :=
      if lineno == -10 then "" else
      match fmt with
      | .Default => s!":{lineno}"
      | .MSVC => s!"({lineno})"
      | .Vi => s!" +{lineno}"
    if filename != "" && filename != "cabs loc unknown" then
      s!"{filename}{lineno}:"
    else
      "ccomp:"

/-- OCaml `Diagnostics.pp_loc`: render a location prefix.  Returns
    `"file:line: "` (line omitted for `file_loc`), or `"ccomp: "` for an
    unknown location. -/
def pp_loc (fmt : loc_format := .Default) (loc : location) : String :=
  loc_text fmt loc ++ " "

private def ansiBold : String := "\x1b[1m"
private def ansiRed : String := "\x1b[31;1m"
private def ansiMagenta : String := "\x1b[35;1m"
private def ansiReset : String := "\x1b[0m"

/-- Render a message the way OCaml's `error`/`warning`/`fatal_error`
    print it (without colour codes). -/
def Message.render (m : Message) (fmt : loc_format := .Default) : String :=
  if m.raw then m.text
  else
    let head := match m.kind with
      | .WarningMsg => "warning: "
      | .ErrorMsg | .FatalErrorMsg | .SuppressedMsg => "error: "
    let key := match m.key with
      | none => ""
      | some s => s!" [{s}]"
    s!"{pp_loc fmt m.loc}{head}{m.text}{key}"

/-- Render with the same ANSI SGR boundaries as OCaml `Diagnostics`: the
    location is bold, errors are bright red, warnings are bright magenta, and
    the diagnostic text plus warning key are bold. Raw messages remain
    byte-for-byte unchanged. -/
def Message.renderColor (m : Message) (fmt : loc_format := .Default) : String :=
  if m.raw then m.text
  else
    let (severityColor, head) := match m.kind with
      | .WarningMsg => (ansiMagenta, "warning:")
      | .ErrorMsg | .FatalErrorMsg | .SuppressedMsg => (ansiRed, "error:")
    let key := match m.key with
      | none => ""
      | some s => s!" [{s}]"
    s!"{ansiBold}{loc_text fmt m.loc}{ansiReset} " ++
      s!"{severityColor}{head}{ansiReset} {ansiBold}{m.text}{key}{ansiReset}"

/-- Upstream's initial colour capability test, factored as a pure predicate
    so runtime initialization can stay in the IO-owning driver layer. -/
def terminalSupportsColor (stderrIsTty : Bool) (term : Option String) : Bool :=
  stderrIsTty && match term with
    | some value => !value.isEmpty && value != "dumb"
    | none => false

/-! ## State -/

/-- The former global `ref`s of `Diagnostics.ml`, gathered in one record. -/
structure DiagState : Type where
  /-- OCaml `num_errors`. -/
  num_errors : Nat := 0
  /-- OCaml `num_warnings`. -/
  num_warnings : Nat := 0
  /-- OCaml `error_fatal` (`-Wfatal-errors`): should errors be fatal. -/
  error_fatal : Bool := false
  /-- OCaml `max_error` (`-fmax-errors`): maximum number of errors,
      `0` means unlimited. -/
  max_error : Nat := 0
  /-- OCaml `diagnostics_show_option`: whether `[-Woption]` is printed. -/
  diagnostics_show_option : Bool := true
  /-- OCaml `diagnostics_format`. -/
  diagnostics_format : loc_format := .Default
  /-- OCaml `color_diagnostics`, initialized by the runtime from stderr and
      `TERM`; pure/default uses remain uncoloured. -/
  color_diagnostics : Bool := false
  /-- OCaml `active_warnings`. -/
  active_warnings : List warning_type :=
    (all_warnings.filter (·.2)).map (·.1)
  /-- OCaml `error_warnings`: warnings treated as errors. -/
  error_warnings : List warning_type := []
  /-- Every non-suppressed message emitted so far, in order (the OCaml
      code prints them to `stderr` instead). -/
  messages : Array Message := #[]
deriving Repr, Inhabited

/-- OCaml `exception Abort`: raised upon fatal errors.  Carries the
    diagnostics state at the time of the abort. -/
structure Abort : Type where
  state : DiagState
deriving Inhabited

/-- The diagnostics monad: OCaml's global mutable state plus the `Abort`
    exception. -/
abbrev Diag : Type → Type := StateT DiagState (Except Abort)

/-- Run a `Diag` computation from a given (default: initial) state. -/
def Diag.run (x : Diag α) (s : DiagState := {}) : Except Abort (α × DiagState) :=
  StateT.run x s

/-- All messages, rendered — whether the computation succeeded or aborted. -/
def Diag.renderedMessages (r : Except Abort (α × DiagState)) : List String :=
  let st := match r with
    | .ok (_, s) => s
    | .error a => a.state
  st.messages.toList.map (·.render st.diagnostics_format)

/-- All messages rendered for stderr. Unlike `renderedMessages`, this honors
    runtime colour capability stored in `DiagState`; raw messages are never
    styled. -/
def Diag.renderedTerminalMessages (r : Except Abort (α × DiagState)) : List String :=
  let st := match r with
    | .ok (_, s) => s
    | .error a => a.state
  st.messages.toList.map fun message =>
    if st.color_diagnostics then message.renderColor st.diagnostics_format
    else message.render st.diagnostics_format

/-! ## Pure state operations (also used for option processing) -/

namespace DiagState

/-- OCaml `Diagnostics.reset`: reset the error counters. -/
def reset (s : DiagState) : DiagState := { s with num_errors := 0, num_warnings := 0 }

/-- OCaml `Diagnostics.error_limit_reached`. -/
def error_limit_reached (s : DiagState) : Bool :=
  s.max_error != 0 && s.num_errors + 1 >= s.max_error

/-- OCaml `Diagnostics.activate_warning w ()`. -/
def activate_warning (w : warning_type) (s : DiagState) : DiagState :=
  if s.active_warnings.contains w then s
  else { s with active_warnings := w :: s.active_warnings }

/-- OCaml `Diagnostics.deactivate_warning w ()`. -/
def deactivate_warning (w : warning_type) (s : DiagState) : DiagState :=
  { s with active_warnings := s.active_warnings.filter (· != w),
           error_warnings := s.error_warnings.filter (· != w) }

/-- OCaml `Diagnostics.warning_as_error w ()`: turn the warning on and
    report it as an error. -/
def warning_as_error (w : warning_type) (s : DiagState) : DiagState :=
  let s := s.activate_warning w
  if s.error_warnings.contains w then s
  else { s with error_warnings := w :: s.error_warnings }

/-- OCaml `Diagnostics.warning_not_as_error w ()`. -/
def warning_not_as_error (w : warning_type) (s : DiagState) : DiagState :=
  { s with error_warnings := s.error_warnings.filter (· != w) }

/-- OCaml `Diagnostics.wall` (`-Wall`): activate all warnings. -/
def wall (s : DiagState) : DiagState :=
  { s with active_warnings := all_warnings.map (·.1) }

/-- OCaml `Diagnostics.wnothing` (`-w`). -/
def wnothing (s : DiagState) : DiagState :=
  { s with active_warnings := [] }

/-- OCaml `Diagnostics.werror` (`-Werror`): make all warnings errors. -/
def werror (s : DiagState) : DiagState :=
  { s with error_warnings := all_warnings.map (·.1) }

/-- OCaml `Diagnostics.key_of_warning`: the `-W...` key for the message. -/
def key_of_warning (s : DiagState) (w : warning_type) : Option String :=
  match w with
  | .Unnamed => none
  | _ => if s.diagnostics_show_option then some ("-W" ++ string_of_warning w) else none

/-- OCaml `Diagnostics.key_add_werror`: add `-Werror` to the printed key. -/
def key_add_werror (s : DiagState) (key : Option String) : Option String :=
  if s.diagnostics_show_option then
    match key with
    | none => some "-Werror"
    | some k => some ("-Werror," ++ k)
  else none

/-- OCaml `Diagnostics.classify_warning`: how a warning is to be
    reported, with its key. -/
def classify_warning (s : DiagState) (w : warning_type) : msg_class × Option String :=
  let key := s.key_of_warning w
  if s.active_warnings.contains w then
    if s.error_warnings.contains w then
      let key := s.key_add_werror key
      if s.error_fatal then (.FatalErrorMsg, key) else (.ErrorMsg, key)
    else (.WarningMsg, key)
  else (.SuppressedMsg, none)

/-- OCaml `Diagnostics.active_warning`: test whether a warning is active
    (to avoid costly checks). -/
def active_warning (s : DiagState) (w : warning_type) : Bool :=
  (s.classify_warning w).1 != .SuppressedMsg

end DiagState

/-! ## Reporting (the `Diag` monad) -/

/-- Internal: OCaml's inner `error key loc fmt` — record an error message
    and bump the counter. -/
private def error_with_key (key : Option String) (loc : location) (msg : String) : Diag Unit :=
  modify fun s =>
    { s with num_errors := s.num_errors + 1,
             messages := s.messages.push { kind := .ErrorMsg, loc, key, text := msg } }

/-- Internal: OCaml's inner `fatal_error key loc fmt` — record the message
    and raise `Abort`. -/
private def fatal_error_with_key (key : Option String) (loc : location) (msg : String) : Diag α := do
  let s ← get
  let s := { s with num_errors := s.num_errors + 1,
                    messages := s.messages.push { kind := .FatalErrorMsg, loc, key, text := msg } }
  set s
  throw ⟨s⟩

/-- OCaml `Diagnostics.error loc fmt ...`: report an error at `loc`.
    Becomes fatal under `-Wfatal-errors` or when `-fmax-errors` is
    reached. -/
def error (loc : location) (msg : String) : Diag Unit := do
  let s ← get
  if s.error_fatal || s.error_limit_reached then fatal_error_with_key none loc msg
  else error_with_key none loc msg

/-- OCaml `Diagnostics.fatal_error loc fmt ...`: report an error and
    abort (`throw Abort`). -/
def fatal_error (loc : location) (msg : String) : Diag α :=
  fatal_error_with_key none loc msg

/-- OCaml `Diagnostics.fatal_error_raw fmt ...`: like `fatal_error` but the
    message is taken verbatim (no location prefix; OCaml appends
    `"Fatal error; compilation aborted."`). -/
def fatal_error_raw (msg : String) : Diag α := do
  let s ← get
  let s := { s with num_errors := s.num_errors + 1,
                    messages := s.messages.push
                      { kind := .FatalErrorMsg, loc := no_loc, key := none,
                        text := msg ++ "Fatal error; compilation aborted.", raw := true } }
  set s
  throw ⟨s⟩

/-- OCaml `Diagnostics.warning loc ty fmt ...`: report a warning of
    category `ty` at `loc`; depending on the `-W` state it is suppressed,
    reported as a warning, as an error, or as a fatal error. -/
def warning (loc : location) (ty : warning_type) (msg : String) : Diag Unit := do
  let s ← get
  match s.classify_warning ty with
  | (.ErrorMsg, key) => error_with_key key loc msg
  | (.FatalErrorMsg, key) => fatal_error_with_key key loc msg
  | (.WarningMsg, key) =>
    set { s with num_warnings := s.num_warnings + 1,
                 messages := s.messages.push { kind := .WarningMsg, loc, key, text := msg } }
  | (.SuppressedMsg, _) => pure ()

/-- OCaml `Diagnostics.reset`. -/
def reset : Diag Unit := modify DiagState.reset

/-- The `"N error(s) detected."` summary line (OCaml prints it in
    `error_summary` and `check_errors`). -/
def summary_line (n : Nat) : String :=
  s!"{n} error{if n == 1 then "" else "s"} detected."

/-- OCaml `Diagnostics.error_summary`: if errors occurred, buffer and return
    the summary line (OCaml prints it), then reset the error counter. -/
def error_summary : Diag (Option String) := do
  let s ← get
  if s.num_errors > 0 then
    let line := summary_line s.num_errors
    set { s with num_errors := 0,
                 messages := s.messages.push
                   { kind := .ErrorMsg, loc := no_loc, key := none,
                     text := line, raw := true } }
    pure (some line)
  else pure none

/-- OCaml `Diagnostics.check_errors`: if errors occurred, record the
    summary line as a message, reset the counter and abort. -/
def check_errors : Diag Unit := do
  let s ← get
  if s.num_errors > 0 then
    let s := { s with num_errors := 0,
                      messages := s.messages.push
                        { kind := .FatalErrorMsg, loc := no_loc, key := none,
                          text := summary_line s.num_errors, raw := true } }
    set s
    throw ⟨s⟩

/-- OCaml `Diagnostics.raise_on_errors`: abort if an error was
    encountered (no summary). -/
def raise_on_errors : Diag Unit := do
  let s ← get
  if s.num_errors > 0 then throw ⟨s⟩

/-- OCaml `Diagnostics.active_warning`. -/
def active_warning (w : warning_type) : Diag Bool :=
  return (← get).active_warning w

/-- OCaml `Diagnostics.activate_warning w ()`. -/
def activate_warning (w : warning_type) : Diag Unit := modify (·.activate_warning w)

/-- OCaml `Diagnostics.deactivate_warning w ()`. -/
def deactivate_warning (w : warning_type) : Diag Unit := modify (·.deactivate_warning w)

/-- OCaml `Diagnostics.warning_as_error w ()`. -/
def warning_as_error (w : warning_type) : Diag Unit := modify (·.warning_as_error w)

/-- OCaml `Diagnostics.warning_not_as_error w ()`. -/
def warning_not_as_error (w : warning_type) : Diag Unit := modify (·.warning_not_as_error w)

/-- Number of errors reported so far (OCaml `!num_errors`). -/
def num_errors : Diag Nat := return (← get).num_errors

/-- Number of warnings reported so far (OCaml `!num_warnings`). -/
def num_warnings : Diag Nat := return (← get).num_warnings

/-- Run `x`; if it aborts, restore the diagnostics state carried by the
    `Abort` (so its messages are kept) and return `none`. -/
def Diag.tryAbort (x : Diag α) : Diag (Option α) :=
  fun s => match x s with
    | .ok (a, s') => .ok (some a, s')
    | .error a => .ok (none, a.state)

/-! ## Command-line options -/

/-- OCaml `Diagnostics.unknown_warning`. -/
def unknown_warning (w : String) : Diag Unit :=
  warning no_loc .Unknown_warning s!"Unknown warning option {w}, ignored."

/-- OCaml `Diagnostics.parse_loc_format` (the argument is the value after
    `-fdiagnostics-format=`). -/
def parse_loc_format (s : String) : Option loc_format :=
  match s with
  | "ccomp" => some .Default
  | "msvc" => some .MSVC
  | "vi" => some .Vi
  | _ => none

/-- OCaml `Diagnostics.warning_options`, folded into one interpreter:
    process a single command-line option.  Returns `true` if the option
    was one of the diagnostics options (and was applied), `false` if it is
    not a diagnostics option at all.  Unknown `-W<x>` options are consumed
    with an `Unknown_warning` warning, as in OCaml. -/
def process_option (opt : String) : Diag Bool := do
  let apply (f : DiagState → DiagState) : Diag Bool := do modify f; pure true
  match opt with
  | "-Wfatal-errors" => apply fun s => { s with error_fatal := true }
  | "-fdiagnostics-color" => pure true
  | "-fno-diagnostics-color" => apply fun s => { s with color_diagnostics := false }
  | "-Werror" => apply DiagState.werror
  | "-Wall" => apply DiagState.wall
  | "-w" => apply DiagState.wnothing
  | "-fno-diagnostics-show-option" => apply fun s => { s with diagnostics_show_option := false }
  | "-fdiagnostics-show-option" => apply fun s => { s with diagnostics_show_option := true }
  | _ =>
    if let some v := opt.dropPrefix? "-fmax-errors=" then
      match v.toString.toNat? with
      | some n => apply fun s => { s with max_error := n }
      | none => pure false
    else if let some v := opt.dropPrefix? "-fdiagnostics-format=" then
      match parse_loc_format v.toString with
      | some f => apply fun s => { s with diagnostics_format := f }
      | none => pure false
    else if let some v := opt.dropPrefix? "-Werror=" then
      match warning_of_string v.toString with
      | some w => apply (DiagState.warning_as_error w)
      | none => pure true   -- OCaml: matched by the `-W.*` regexp -> unknown_warning
    else if let some v := opt.dropPrefix? "-Wno-error=" then
      match warning_of_string v.toString with
      | some w => apply (DiagState.warning_not_as_error w)
      | none => pure true   -- OCaml: matched by the `-Wno-.*` regexp -> ignored
    else if let some v := opt.dropPrefix? "-Wno-" then
      match warning_of_string v.toString with
      | some w => apply (DiagState.deactivate_warning w)
      | none => pure true   -- OCaml: `-Wno-.*` is silently ignored
    else if let some v := opt.dropPrefix? "-W" then
      match warning_of_string v.toString with
      | some w => apply (DiagState.activate_warning w)
      | none => do unknown_warning opt; pure true
    else pure false

/-- OCaml `Diagnostics.warning_help`. -/
def warning_help : String :=
"Diagnostic options:
  -Wall              Enable all warnings
  -W<warning>        Enable the specific <warning>
  -Wno-<warning>     Disable the specific <warning>
  -Werror            Make all warnings into errors
  -Werror=<warning>  Turn <warning> into an error
  -Wno-error=<warning> Turn <warning> into a warning even if -Werror is
                       specified
  -Wfatal-errors     Turn all errors into fatal errors aborting the compilation
  -fdiagnostics-color Turn on colored diagnostics
  -fno-diagnostics-color Turn of colored diagnostics
  -fmax-errors=<n>   Maximum number of errors to report
  -fdiagnostics-show-option Print the option name with mappable diagnostics
  -fno-diagnostics-show-option Turn of printing of options with mappable
                               diagnostics
"

end LCC.Cparser.Diagnostics
