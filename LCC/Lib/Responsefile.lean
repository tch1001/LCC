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

private def scanGNU : Nat → quoteMode → List Char → Bool → List Char → List String → List String
  | 0, _, _, inWord, buffer, words =>
      let (_, _, words) := stash inWord buffer words
      words.reverse
  | fuel + 1, mode, chars, inWord, buffer, words =>
      match mode with
      | .unquoted =>
          match chars with
          | [] =>
              let (_, _, words) := stash inWord buffer words
              words.reverse
          | c :: rest =>
              if isWhitespace c then
                let (inWord', buffer', words') := stash inWord buffer words
                scanGNU fuel .unquoted rest inWord' buffer' words'
              else if c == '\'' then
                scanGNU fuel .single rest true buffer words
              else if c == '"' then
                scanGNU fuel .double rest true buffer words
              else if c == '\\' then
                match rest with
                | next :: remaining =>
                    scanGNU fuel .unquoted remaining true (next :: buffer) words
                | [] => scanGNU fuel .unquoted [] true ('\\' :: buffer) words
              else
                scanGNU fuel .unquoted rest true (c :: buffer) words
      | .single =>
          match chars with
          | [] =>
              let (_, _, words) := stash inWord buffer words
              words.reverse
          | '\'' :: rest => scanGNU fuel .unquoted rest inWord buffer words
          | '\\' :: rest =>
              match rest with
              | next :: remaining =>
                  scanGNU fuel .single remaining true (next :: buffer) words
              | [] => scanGNU fuel .single [] true ('\\' :: buffer) words
          | c :: rest => scanGNU fuel .single rest true (c :: buffer) words
      | .double =>
          match chars with
          | [] =>
              let (_, _, words) := stash inWord buffer words
              words.reverse
          | '"' :: rest => scanGNU fuel .unquoted rest inWord buffer words
          | '\\' :: rest =>
              match rest with
              | next :: remaining =>
                  scanGNU fuel .double remaining true (next :: buffer) words
              | [] => scanGNU fuel .double [] true ('\\' :: buffer) words
          | c :: rest => scanGNU fuel .double rest true (c :: buffer) words

/-- Parse GNU-style response-file quoting.  Unterminated quotes are tolerated,
    matching CompCert's lexer. -/
def parseGNU (contents : String) : List String :=
  scanGNU (contents.toList.length + 1) .unquoted contents.toList false [] []

inductive Error : Type where
  | cycle (filename : String)
  | io (filename message : String)
deriving Repr, DecidableEq, Inhabited

def Error.message : Error → String
  | .cycle filename => "cycle in response files: " ++ filename
  | .io filename message => "cannot read response file " ++ filename ++ ": " ++ message

/- OCaml `Str` makes `.` stop at a newline and lets `$` match immediately
   before one.  Thus `@foo\nignored`, although unusual, names `foo`. -/
private def responseFilename? (argument : String) : Option String :=
  match argument.toList with
  | '@' :: filename => some (String.ofList (filename.takeWhile (fun c => c != '\n')))
  | _ => none

private def expandAll (arguments : List String) : IO (Except Error (List String)) := do
  /- Each pending argument carries the response-file path that led to it.
     Keeping that path with the work item preserves CompCert's per-branch
     cycle check while allowing the worklist to be processed iteratively. -/
  let mut pending : List (List String × String) :=
    arguments.map (fun argument => ([], argument))
  let mut output : List String := []
  let mut failure : Option Error := none
  while !pending.isEmpty && failure.isNone do
    match pending with
    | [] => pure ()
    | (seen, argument) :: rest =>
        pending := rest
        match responseFilename? argument with
        | some filename =>
          if seen.contains filename then
            failure := some (.cycle filename)
          else
            try
              let contents ← IO.FS.readFile (System.FilePath.mk filename)
              let nested := (parseGNU contents).map
                (fun nestedArgument => (filename :: seen, nestedArgument))
              pending := nested ++ pending
            catch error =>
              failure := some (.io filename (toString error))
        | none =>
          output := argument :: output
  match failure with
  | some error => pure (.error error)
  | none => pure (.ok output.reverse)

/-- Expand every `@file` argument recursively, preserving order and detecting
    cycles along each response-file expansion path. -/
def expandArgs (arguments : List String) : IO (Except Error (List String)) :=
  expandAll arguments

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

private def needsDiabQuote (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '"'

/-- Quote an argument using GNU `writeargv` conventions. -/
def gnu_quote (argument : String) : String :=
  argument.toList.foldl (fun output c =>
    output ++ if needsGnuEscape c then "\\" ++ String.singleton c
    else String.singleton c) ""

/-- Quote an argument using Diab response-file conventions. -/
def diab_quote (argument : String) : String :=
  if argument.any needsDiabQuote then
    "\"" ++ argument.toList.foldl (fun output c =>
      output ++ if c == '"' then "\\\"" else String.singleton c) "" ++ "\""
  else
    argument

#guard parseGNU "\"@nested\nignored\" tail" = ["@nested\nignored", "tail"]
#guard responseFilename? "@nested\nignored" = some "nested"
#guard
  let argument := String.ofList ['a', Char.ofNat 12, 'b']
  diab_quote argument == argument

end LCC.Responsefile
