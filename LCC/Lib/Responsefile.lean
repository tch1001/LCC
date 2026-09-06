/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Responsefile.mll`/`Responsefile.ml`.

  Response-file expansion is an executable boundary in CompCert.  File
  access is therefore explicit in `IO`, while the GNU lexer, quoting helpers,
  and recursive argument expansion remain ordinary Lean definitions.
-/

namespace LCC.Responsefile

private inductive quoteMode : Type where
  | unquoted
  | single
  | double

private def isWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == Char.ofNat 12

private def stash (inWord : Bool) (buffer : List Char) (words : List String) :
    Bool × List Char × List String :=
  if inWord then
    (false, [], String.ofList buffer.reverse :: words)
  else
    (false, [], words)

private partial def scanGNU (mode : quoteMode) (chars : List Char) (inWord : Bool)
    (buffer : List Char) (words : List String) : List String :=
  match mode with
  | .unquoted =>
      match chars with
      | [] =>
          let (_, _, words) := stash inWord buffer words
          words.reverse
      | c :: rest =>
          if isWhitespace c then
            let (inWord', buffer', words') := stash inWord buffer words
            scanGNU .unquoted rest inWord' buffer' words'
          else if c == '\'' then
            scanGNU .single rest true buffer words
          else if c == '"' then
            scanGNU .double rest true buffer words
          else if c == '\\' then
            match rest with
            | next :: remaining => scanGNU .unquoted remaining true (next :: buffer) words
            | [] => scanGNU .unquoted [] true ('\\' :: buffer) words
          else
            scanGNU .unquoted rest true (c :: buffer) words
  | .single =>
      match chars with
      | [] =>
          let (_, _, words) := stash inWord buffer words
          words.reverse
      | '\'' :: rest => scanGNU .unquoted rest inWord buffer words
      | '\\' :: rest =>
          match rest with
          | next :: remaining => scanGNU .single remaining true (next :: buffer) words
          | [] => scanGNU .single [] true ('\\' :: buffer) words
      | c :: rest => scanGNU .single rest true (c :: buffer) words
  | .double =>
      match chars with
      | [] =>
          let (_, _, words) := stash inWord buffer words
          words.reverse
      | '"' :: rest => scanGNU .unquoted rest inWord buffer words
      | '\\' :: rest =>
          match rest with
          | next :: remaining => scanGNU .double remaining true (next :: buffer) words
          | [] => scanGNU .double [] true ('\\' :: buffer) words
      | c :: rest => scanGNU .double rest true (c :: buffer) words

/-- Parse GNU-style response-file quoting.  Unterminated quotes are tolerated,
    matching CompCert's lexer. -/
def parseGNU (contents : String) : List String :=
  scanGNU .unquoted contents.toList false [] []

inductive Error : Type where
  | cycle (filename : String)
  | io (filename message : String)
deriving Repr, DecidableEq, Inhabited

def Error.message : Error → String
  | .cycle filename => "cycle in response files: " ++ filename
  | .io filename message => "cannot read response file " ++ filename ++ ": " ++ message

mutual
  private partial def expandOne (seen : List String) (argument : String) :
      IO (Except Error (List String)) := do
    if argument.startsWith "@" then
      let filename := (argument.drop 1).toString
      if seen.contains filename then
        pure (.error (.cycle filename))
      else
        try
          let contents ← IO.FS.readFile (System.FilePath.mk filename)
          expandAll (filename :: seen) (parseGNU contents)
        catch error =>
          pure (.error (.io filename (toString error)))
    else
      pure (.ok [argument])

  private partial def expandAll (seen : List String) (arguments : List String) :
      IO (Except Error (List String)) := do
    match arguments with
    | [] => pure (.ok [])
    | argument :: rest =>
        match ← expandOne seen argument with
        | .error error => pure (.error error)
        | .ok expanded =>
            match ← expandAll seen rest with
            | .error error => pure (.error error)
            | .ok remaining => pure (.ok (expanded ++ remaining))
end

/-- Expand every `@file` argument recursively, preserving order and detecting
    cycles along each response-file expansion path. -/
def expandArgs (arguments : List String) : IO (Except Error (List String)) :=
  expandAll [] arguments

/-- Array-shaped response-file expansion, corresponding to OCaml `expandargv`.
    File-system failures and cycles are reported as `IO` errors at this
    executable boundary. -/
def expandargv (arguments : Array String) : IO (Array String) := do
  match ← expandArgs arguments.toList with
  | .ok expanded => pure expanded.toArray
  | .error error => throw (IO.userError error.message)

private def needsGnuEscape (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\\' ||
    c == '\'' || c == '"'

/-- Quote an argument using GNU `writeargv` conventions. -/
def gnu_quote (argument : String) : String :=
  argument.toList.foldl (fun output c =>
    output ++ if needsGnuEscape c then "\\" ++ String.singleton c
    else String.singleton c) ""

/-- Quote an argument using Diab response-file conventions. -/
def diab_quote (argument : String) : String :=
  if argument.any (fun c => isWhitespace c || c == '"') then
    "\"" ++ argument.toList.foldl (fun output c =>
      output ++ if c == '"' then "\\\"" else String.singleton c) "" ++ "\""
  else
    argument

end LCC.Responsefile
