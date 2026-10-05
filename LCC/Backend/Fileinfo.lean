/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Fileinfo.ml`.

  The OCaml module owns a hash table of file names, a `last_file` reference,
  and (when requested) file handles owned by `Printlines`.  This port keeps
  that observable state explicit and makes rendering pure.  Callers can
  preload source contents in `State.source_files`; `enter_filename` then
  creates the same per-file cursor that CompCert opens under `-S` or `-dasm`.
  Filesystem loading itself remains outside this module.
-/

import LCC.Lib.Printlines

namespace LCC
namespace Fileinfo

/-! ## Explicit state -/

/-- The command-line setting read by `Fileinfo.print_file_line*`. -/
structure Config : Type where
  /-- CompCert's `Clflags.option_g`. -/
  option_g : Bool := false
  /-- CompCert's `Clflags.option_S`; enables source-line buffers. -/
  option_S : Bool := false
  /-- CompCert's `Clflags.option_dasm`; enables source-line buffers. -/
  option_dasm : Bool := false
  deriving Repr, Inhabited

/-- The mutable state of `backend/Fileinfo.ml`, made persistent. -/
structure State : Type where
  /-- CompCert's `filename_info`, newest entry first. -/
  filename_info : List (String × Nat) := []
  /-- Per-binding `Printlines` cursors, aligned with `filename_info`.

  An explicit `none` is retained for a file that could not be opened, so a
  newer duplicate binding cannot accidentally reuse an older cursor. -/
  filebuf_info : List (String × Option Printlines.Filebuf) := []
  /-- Source contents supplied by the caller, standing in for the filesystem.

  The newest binding wins, like OCaml's `Hashtbl.add`/`Hashtbl.find`. -/
  source_files : List (String × String) := []
  /-- CompCert's `last_file`, used by the Diab renderer. -/
  last_file : String := ""
  /-- The explicit replacement for the relevant `Clflags` globals. -/
  config : Config := {}
  deriving Repr, Inhabited

/-- State used by a fresh compiler invocation. -/
def defaultState : State := {}

/-- A pure renderer result.  `state` is the state after rendering `text`. -/
structure RenderResult : Type where
  state : State
  text : String
  deriving Repr, Inhabited

/-- A pure `.file` renderer also returns the allocated file number. -/
structure FileResult extends RenderResult where
  number : Nat
  deriving Repr, Inhabited

/-! ## Filename table -/

private def lookup_filename : String → List (String × Nat) → Option Nat
  | _, [] => none
  | file, (name, number) :: rest =>
      if name = file then some number else lookup_filename file rest

private def lookup_source : String → List (String × String) → Option String
  | _, [] => none
  | file, (name, contents) :: rest =>
      if name = file then some contents else lookup_source file rest

private def lookup_filebuf :
    String → List (String × Option Printlines.Filebuf) → Option Printlines.Filebuf
  | _, [] => none
  | file, (name, filebuf) :: rest =>
      if name = file then filebuf else lookup_filebuf file rest

private def update_filebuf (file : String) (filebuf : Printlines.Filebuf) :
    List (String × Option Printlines.Filebuf) →
      List (String × Option Printlines.Filebuf)
  | [] => []
  | (name, current) :: rest =>
      if name = file then
        (name, some filebuf) :: rest
      else
        (name, current) :: update_filebuf file filebuf rest

/-- Look up a filename without changing the persistent state. -/
def filename_number (state : State) (file : String) : Option Nat :=
  lookup_filename file state.filename_info

/-- Reset filename numbering and the Diab renderer's previous-file marker. -/
def reset_filenames (state : State) : State :=
  { state with filename_info := [], filebuf_info := [], last_file := "" }

/-- Close all source buffers and reset filename state.

`Printlines.Filebuf` owns immutable contents in Lean, so dropping every cursor
has the same observable effect as closing the OCaml channels. -/
def close_filenames (state : State) : State :=
  reset_filenames state

/-- Allocate the next CompCert filename number and record the filename.

The result is `(nextState, number)`, so callers can thread the state without
using hidden global mutation. -/
def enter_filename (state : State) (file : String) : State × Nat :=
  let number := state.filename_info.length + 1
  let filebuf :=
    if state.config.option_S || state.config.option_dasm then
      (lookup_source file state.source_files).map Printlines.ofString
    else
      none
  ({ state with
      filename_info := (file, number) :: state.filename_info
      filebuf_info := (file, filebuf) :: state.filebuf_info },
    number)

/-- Copy one requested source line from the cached per-file cursor.

Missing source contents and nonexistent lines are silent, matching
`Fileinfo.ml`'s failed-open and failed-`Printlines.move` paths. -/
private def copy_source_line (state : State) (pref file : String)
    (line : Nat) : RenderResult :=
  match lookup_filebuf file state.filebuf_info with
  | none => { state := state, text := "" }
  | some filebuf =>
      match Printlines.copy pref filebuf line line with
      | none => { state := state, text := "" }
      | some (text, nextFilebuf) =>
          { state := { state with
              filebuf_info := update_filebuf file nextFilebuf state.filebuf_info }
            text := text }

/-! ## String quoting -/

/-- Three-digit octal, matching `Printf "\\%03o"`. -/
def octal3 (n : Nat) : String :=
  let digits := Nat.toDigits 8 n
  String.ofList (List.replicate (3 - digits.length) '0' ++ digits)

/-- Quote a string using the C-string syntax used by CompCert's assembler
    directives. -/
def quote_string (s : String) : String :=
  let body := s.foldl (fun (acc : String) (c : Char) =>
    if c = '"' ∨ c = '\\' then acc ++ "\\" ++ c.toString
    else if c = '\n' then acc ++ "\\n"
    else if c = '\t' then acc ++ "\\t"
    else if c.toNat < 0x20 then acc ++ "\\" ++ octal3 c.toNat
    else acc ++ c.toString) ""
  "\"" ++ body ++ "\""

/-! ## GNU `.file`/`.loc` rendering -/

/-- Render a `.file` directive on first use of `file`.

Repeated uses return an empty directive string while preserving the existing
number. -/
def render_file (state : State) (file : String) : FileResult :=
  match filename_number state file with
  | some number =>
      { state := state, number := number, text := "" }
  | none =>
      let (nextState, number) := enter_filename state file
      { state := nextState
        number := number
        text := s!"\t.file\t{number} {quote_string file}\n" }

/-- Source-compatible pure name for `Fileinfo.print_file`. -/
def print_file (state : State) (file : String) : FileResult :=
  render_file state file

/-- Render a GNU DWARF2 source location.

When `-S` or `-dasm` supplied a source buffer, the requested source line is
emitted after the directives, with `pref` prepended by `Printlines.copy`. -/
def render_file_line (state : State) (pref : String) (file : String)
    (line : Nat) : RenderResult :=
  if state.config.option_g && file ≠ "" then
    let rendered := render_file state file
    let copied := copy_source_line rendered.state pref file line
    { state := copied.state
      text := rendered.text ++ s!"\t.loc\t{rendered.number} {line}\n" ++
        copied.text }
  else
    { state := state, text := "" }

/-- Source-compatible pure name for `Fileinfo.print_file_line`. -/
def print_file_line (state : State) (pref : String) (file : String)
    (line : Nat) : RenderResult :=
  render_file_line state pref file line

/-! ## Diab `.d2file`/`.d2line` rendering -/

/-- Render a Diab C 5 DWARF2-style source location.

`.d2file` is emitted only when the file changes, while `.d2line` is emitted
for every enabled, non-empty source location. -/
def render_file_line_d2 (state : State) (pref : String) (file : String)
    (line : Nat) : RenderResult :=
  if state.config.option_g && file ≠ "" then
    let registeredState :=
      match filename_number state file with
      | some _ => state
      | none => (enter_filename state file).1
    let fileDirective :=
      if file ≠ registeredState.last_file then
        s!"\t.d2file\t{quote_string file}\n"
      else
        ""
    let copied := copy_source_line
      { registeredState with last_file := file } pref file line
    { state := copied.state
      text := fileDirective ++ s!"\t.d2line\t{line}\n" ++ copied.text }
  else
    { state := state, text := "" }

/-- Source-compatible pure name for `Fileinfo.print_file_line_d2`. -/
def print_file_line_d2 (state : State) (pref : String) (file : String)
    (line : Nat) : RenderResult :=
  render_file_line_d2 state pref file line

/-! ## Small executable checks -/

#guard quote_string "a\n\t\"\\" = "\"a\\n\\t\\\"\\\\\""
#guard quote_string "\x01\r" = "\"\\001\\015\""
#guard (print_file defaultState "main.c").number = 1
#guard (print_file (print_file defaultState "main.c").state "other.c").number = 2
#guard (print_file defaultState "main.c").text = "\t.file\t1 \"main.c\"\n"
#guard
  (print_file_line { config := { option_g := true } } "" "main.c" 7).text =
    "\t.file\t1 \"main.c\"\n\t.loc\t1 7\n"
#guard
  (print_file_line_d2 { config := { option_g := true } } "" "main.c" 7).text =
    "\t.d2file\t\"main.c\"\n\t.d2line\t7\n"
#guard
  let state : State :=
    { config := { option_g := true, option_S := true }
      source_files := [("main.c", "one\r\ntwo\n")] }
  let second := print_file_line state "# " "main.c" 2
  let first := print_file_line second.state "# " "main.c" 1
  second.text = "\t.file\t1 \"main.c\"\n\t.loc\t1 2\n# two\n" ∧
    first.text = "\t.loc\t1 1\n# one \n"
#guard
  let state : State :=
    { config := { option_g := true, option_dasm := true }
      source_files := [("main.c", "return;\n")] }
  let first := print_file_line_d2 state "; " "main.c" 1
  let again := print_file_line_d2 first.state "; " "main.c" 1
  first.text = "\t.d2file\t\"main.c\"\n\t.d2line\t1\n; return;\n" ∧
    again.text = "\t.d2line\t1\n; return;\n"
#guard
  let state : State :=
    { config := { option_g := true }
      source_files := [("main.c", "not copied\n")] }
  (print_file_line state "# " "main.c" 1).text =
    "\t.file\t1 \"main.c\"\n\t.loc\t1 1\n"
#guard
  let first := enter_filename defaultState "same.c"
  let second := enter_filename first.1 "same.c"
  filename_number second.1 "same.c" = some 2
#guard
  let state : State :=
    { config := { option_g := true, option_S := true }
      source_files := [("same.c", "old cursor\n")] }
  let opened := (enter_filename state "same.c").1
  let shadowed :=
    (enter_filename { opened with config := { option_g := true } } "same.c").1
  (print_file_line shadowed "# " "same.c" 1).text = "\t.loc\t2 1\n"

end Fileinfo
end LCC
