/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Driveraux.ml` (OCaml, unverified in CompCert too).

  The executable driver uses this module for process invocation, temporary
  files, output-name selection, and the deferred linker-action list. OCaml's
  process/file globals are represented by explicit arguments and `IO` actions.
-/
import LCC.Driver.Clflags
import LCC.Common.Errors
import LCC.Lib.Camlcoq
import LCC.Lib.Responsefile

namespace LCC.Driveraux

open LCC

/-! ## External-command configuration -/

inductive response_file_style : Type where
  | Gnu
  | Diab
  | Unsupported
deriving Repr, DecidableEq, Inhabited

structure Config : Type where
  verbose : Bool := false
  responseFileStyle : response_file_style := .Unsupported
  responseFileThreshold : Nat := 7000
deriving Repr, Inhabited

private def pathOf (s : String) : System.FilePath := ⟨s⟩

private def quoteForLog (s : String) : String :=
  if s.any fun c => c == ' ' || c == '\t' || c == '"' then
    "\"" ++ s ++ "\""
  else s

private def responseFileQuote : response_file_style → String → String
  | .Gnu => Responsefile.gnu_quote
  | .Diab => Responsefile.diab_quote
  | .Unsupported => id

private def responseFileContents (style : response_file_style) (args : List String) : String :=
  String.intercalate " " ((args.drop 1).map (responseFileQuote style))

/- The two target syntaxes intentionally differ: GNU escapes whitespace and
  quotes with backslashes, while Diab only adds double quotes when needed. -/
#guard responseFileContents .Gnu ["cc", "a b"] == "a\\ b"
#guard responseFileContents .Diab ["dcc", "a b"] == "\"a b\""
#guard responseFileContents .Diab ["dcc", "a\\b"] == "a\\b"

private def commandName (args : List String) : Option String := args.head?

private def logCommand (cfg : Config) (stdout : Option System.FilePath)
    (args : List String) : IO Unit := do
  if cfg.verbose then
    let redirection := match stdout with
      | none => ""
      | some f => s!" > {f}"
    IO.eprintln ("+ " ++ String.intercalate " " (args.map quoteForLog) ++ redirection)

private def commandDirect (cfg : Config) (stdout : Option System.FilePath)
    (args : List String) : IO Nat := do
  let some cmd := commandName args
    | throw (IO.userError "cannot execute an empty command")
  let rest := args.drop 1
  logCommand cfg stdout args
  match stdout with
  | none =>
      let child ← IO.Process.spawn { cmd := cmd, args := rest.toArray }
      return (← child.wait).toNat
  | some file =>
      let child ← IO.Process.spawn
        { cmd := cmd, args := rest.toArray, stdout := .piped }
      let output ← child.stdout.readToEnd
      let code ← child.wait
      IO.FS.writeFile file output
      return code.toNat

private def shouldUseResponseFile (cfg : Config) (args : List String) : Bool :=
  cfg.responseFileStyle != .Unsupported &&
    args.foldl (fun n arg => n + arg.length + 1) 0 > cfg.responseFileThreshold

private def commandWithResponseFile (cfg : Config) (stdout : Option System.FilePath)
    (args : List String) : IO Nat := do
  let some cmd := commandName args
    | throw (IO.userError "cannot execute an empty command")
  let (handle, response) ← IO.FS.createTempFile
  handle.flush
  let contents := responseFileContents cfg.responseFileStyle args
  IO.FS.writeFile response contents
  let rspPrefix := match cfg.responseFileStyle with
    | .Gnu => "@"
    | .Diab => "-@"
    | .Unsupported => "@"
  let result ← commandDirect cfg stdout [cmd, rspPrefix ++ response.toString]
  try IO.FS.removeFile response catch _ => pure ()
  pure result

/-- CompCert `Driveraux.command`: run an external tool and return its exit code.
    Long commands use a GNU/Diab response file when requested by `Config`. -/
def command (args : List String) (stdout : Option System.FilePath := none)
    (cfg : Config := {}) : IO Nat :=
  if shouldUseResponseFile cfg args then
    commandWithResponseFile cfg stdout args
  else
    commandDirect cfg stdout args

/-- Report a failed external command as an `IO` error. -/
def command_error (name : String) (exitCode : Nat) : IO α :=
  throw (IO.userError s!"{name} command failed with exit code {exitCode} (use -v to see invocation)")

/-! ## Temporary and input files -/

/-- CompCert `Driveraux.safe_remove`: ignore a missing/unremovable temporary. -/
def safe_remove (file : System.FilePath) : IO Unit :=
  try IO.FS.removeFile file catch _ => pure ()

/-- Create a temporary file and append the requested suffix to its path. -/
def tmp_file (suffix : String) : IO System.FilePath := do
  let (handle, file) ← IO.FS.createTempFile
  handle.flush
  if suffix.isEmpty then
    pure file
  else
    let target : System.FilePath := ⟨file.toString ++ suffix⟩
    try
      IO.FS.rename file target
      pure target
    catch _ =>
      pure file

/-- Ensure that an input path exists before invoking the compiler pipeline. -/
def ensure_inputfile_exists (name : String) : IO Unit := do
  let path := pathOf name
  try
    let _ ← path.metadata
    pure ()
  catch _ =>
    throw (IO.userError s!"no such file or directory: '{name}'")

/-! ## Output-name selection -/

private def sourceStem (sourceFile : String) : String :=
  let path := pathOf sourceFile
  path.fileStem.getD (path.fileName.getD sourceFile)

/-- CompCert `Driveraux.output_filename`. -/
def output_filename (flags : Clflags) (final : Bool) (sourceFile suffix : String) : String :=
  match flags.option_o, final with
  | some file, true => file
  | _, _ => sourceStem sourceFile ++ suffix

/-- CompCert `Driveraux.output_filename_default`. -/
def output_filename_default (flags : Clflags) (defaultFile : String) : String :=
  flags.option_o.getD defaultFile

/-! ## Error-message rendering -/

private def errorFragment (externAtom : Pos → String) : Errcode → String
  | .MSG text => text
  | .CTX id => externAtom id
  | .POS id => toString (I32.signed (Camlcoq.P.toInt32 id))

/-- Pure counterpart of CompCert `Driveraux.print_error`.  The atom-name
    lookup hidden in OCaml's global `Camlcoq` table is an explicit argument;
    message fragments are concatenated without separators or a newline. -/
def print_error (externAtom : Pos → String) (message : Errmsg) : String :=
  String.join (message.map (errorFragment externAtom))

#guard print_error (fun id => "$" ++ toString id.toNat)
    [.MSG "At ", .CTX (Pos.ofNat 7), .MSG ", PC ", .POS (Pos.ofNat 2147483648)] ==
  "At $7, PC -2147483648"

/-! ## Deferred linker actions -/

private def splitComma (chars : List Char) (current : List Char)
    (parts : List String) : List String :=
  match chars with
  | [] =>
      if current.isEmpty then parts.reverse
      else (String.ofList current.reverse :: parts).reverse
  | ',' :: rest => splitComma rest [] (String.ofList current.reverse :: parts)
  | c :: rest => splitComma rest (c :: current) parts

private def dropLeadingEmpty : List String → List String
  | "" :: rest => dropLeadingEmpty rest
  | parts => parts

/-- CompCert `Driveraux.explode_comma_option`: split a comma-separated tool
    option, dropping its first field (the option prefix).  This mirrors
    `Str.split (regexp ",")` followed by `List.tl`: leading and trailing
    empty fields are omitted, while empty fields between commas are kept. -/
def explode_comma_option (text : String) : List String :=
  match dropLeadingEmpty (splitComma text.toList [] []) with
  | [] => []
  | _ :: rest => rest

structure Action : Type where
  transform : String → String
  argument : String

structure ActionState : Type where
  actions : List Action := []
deriving Inhabited

/-- CompCert `Driveraux.push_action`. -/
def push_action (transform : String → String) (argument : String)
    (state : ActionState) : ActionState :=
  { state with actions := { transform, argument } :: state.actions }

/-- CompCert `Driveraux.push_linker_arg`. -/
def push_linker_arg (argument : String) (state : ActionState) : ActionState :=
  push_action id argument state

/-- Execute deferred actions in their original command-line order. -/
def perform_actions (state : ActionState) : List String :=
  state.actions.reverse.map fun action => action.transform action.argument

end LCC.Driveraux
