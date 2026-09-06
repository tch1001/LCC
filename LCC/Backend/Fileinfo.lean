/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Fileinfo.ml`.

  The OCaml module owns a hash table of file names, a `last_file` reference,
  and (when requested) file handles owned by `Printlines`.  This port keeps
  the observable filename/directive state explicit and makes all rendering
  pure.  The source-file handles are intentionally not represented: opening,
  reading, and closing a source file would reintroduce filesystem IO into
  this standalone module.  Consequently the `pref` argument of the two
  line-rendering functions is accepted for source compatibility but does not
  copy source text into the output.
-/

namespace LCC
namespace Fileinfo

/-! ## Explicit state -/

/-- The command-line setting read by `Fileinfo.print_file_line*`. -/
structure Config : Type where
  /-- CompCert's `Clflags.option_g`. -/
  option_g : Bool := false
  deriving Repr, Inhabited

/-- The mutable state of `backend/Fileinfo.ml`, made persistent. -/
structure State : Type where
  /-- CompCert's `filename_info`, newest entry first. -/
  filename_info : List (String × Nat) := []
  /-- CompCert's `last_file`, used by the Diab renderer. -/
  last_file : String := ""
  /-- The explicit replacement for `Clflags.option_g`. -/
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

/-- Look up a filename without changing the persistent state. -/
def filename_number (state : State) (file : String) : Option Nat :=
  lookup_filename file state.filename_info

/-- Reset filename numbering and the Diab renderer's previous-file marker. -/
def reset_filenames (state : State) : State :=
  { state with filename_info := [], last_file := "" }

/-- Close all source buffers and reset filename state.

There are no source buffers in this IO-free port, so closing has exactly the
same state effect as `reset_filenames`. -/
def close_filenames (state : State) : State :=
  reset_filenames state

/-- Allocate the next CompCert filename number and record the filename.

The result is `(nextState, number)`, so callers can thread the state without
using hidden global mutation. -/
def enter_filename (state : State) (file : String) : State × Nat :=
  let number := state.filename_info.length + 1
  ({ state with filename_info := (file, number) :: state.filename_info }, number)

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

The `pref` parameter is retained from `Printlines.copy`; it is not emitted
because source-file IO is outside this module's boundary. -/
def render_file_line (state : State) (_pref : String) (file : String)
    (line : Nat) : RenderResult :=
  if state.config.option_g && file ≠ "" then
    let rendered := render_file state file
    { state := rendered.state
      text := rendered.text ++ s!"\t.loc\t{rendered.number} {line}\n" }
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
def render_file_line_d2 (state : State) (_pref : String) (file : String)
    (line : Nat) : RenderResult :=
  if state.config.option_g && file ≠ "" then
    let rendered := render_file state file
    let fileDirective :=
      if file ≠ rendered.state.last_file then
        s!"\t.d2file\t{quote_string file}\n"
      else
        ""
    { state := { rendered.state with last_file := file }
      text := fileDirective ++ s!"\t.d2line\t{line}\n" }
  else
    { state := state, text := "" }

/-- Source-compatible pure name for `Fileinfo.print_file_line_d2`. -/
def print_file_line_d2 (state : State) (pref : String) (file : String)
    (line : Nat) : RenderResult :=
  render_file_line_d2 state pref file line

/-! ## Small executable checks -/

#guard quote_string "a\n\t\"\\" = "\"a\\n\\t\\\"\\\\\""
#guard (print_file defaultState "main.c").number = 1
#guard (print_file (print_file defaultState "main.c").state "other.c").number = 2
#guard (print_file defaultState "main.c").text = "\t.file\t1 \"main.c\"\n"
#guard
  (print_file_line { config := { option_g := true } } "" "main.c" 7).text =
    "\t.file\t1 \"main.c\"\n\t.loc\t1 7\n"
#guard
  (print_file_line_d2 { config := { option_g := true } } "" "main.c" 7).text =
    "\t.d2file\t\"main.c\"\n\t.d2line\t7\n"

end Fileinfo
end LCC
