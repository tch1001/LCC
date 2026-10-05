/-
  LCC — Lean C Compiler
  Port of CompCert `lib/Readconfig.mll`.

  The OCaml lexer stores bindings in a mutable hash table.  This port keeps
  the same file format and diagnostics while returning an explicit table;
  repeated keys are prepended, so lookup observes the latest binding just as
  `Hashtbl.add`/`Hashtbl.find_opt` do in the source.
-/

namespace LCC.Readconfig

structure Table : Type where
  bindings : List (String × List String) := []
deriving Repr, Inhabited

def empty : Table := {}

def key_val (table : Table) (key : String) : Option (List String) :=
  (table.bindings.find? (fun binding => binding.1 == key)).map (·.2)

private def addBinding (table : Table) (key : String) (value : List String) : Table :=
  { bindings := (key, value) :: table.bindings }

structure Error : Type where
  filename : String
  line : Nat
  detail : String
deriving Repr, DecidableEq, Inhabited

def Error.message (error : Error) : String :=
  s!"{error.filename}:{error.line}:{error.detail}"

private def isHorizontal (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == Char.ofNat 12 || c == '\r'

private def isIdentStart (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'

private def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0' ≤ c && c ≤ '9') || c == '.'

private def consumeHorizontal : List Char → List Char
  | c :: rest => if isHorizontal c then consumeHorizontal rest else c :: rest
  | [] => []

private def consumeNewline : List Char → Option (List Char)
  | '\n' :: rest => some rest
  | '\r' :: rest => consumeCarriageReturns rest
  | _ => none
where
  consumeCarriageReturns : List Char → Option (List Char)
    | '\r' :: rest => consumeCarriageReturns rest
    | '\n' :: rest => some rest
    | _ => none

private def stash (inWord : Bool) (buffer : List Char) (words : List String) :
    Bool × List Char × List String :=
  if inWord then
    (false, [], String.ofList buffer.reverse :: words)
  else
    (false, [], words)

private inductive valueMode : Type where
  | unquoted
  | single
  | double

structure ValueResult : Type where
  remaining : List Char
  line : Nat
  words : List String

private def finishValue (remaining : List Char) (line : Nat) (inWord : Bool)
    (buffer : List Char) (words : List String) : ValueResult :=
  let (_, _, words') := stash inWord buffer words
  { remaining := remaining, line := line, words := words'.reverse }

private def scanValue (fuel : Nat) (filename : String) (mode : valueMode)
    (chars : List Char) (line : Nat) (inWord : Bool) (buffer : List Char)
    (words : List String) : Except Error ValueResult :=
  match fuel with
  | 0 => .error { filename, line, detail := "configuration parser fuel exhausted" }
  | fuel + 1 =>
      match mode with
      | .unquoted =>
          match chars with
          | [] => .ok (finishValue [] line inWord buffer words)
          | '\n' :: rest => .ok (finishValue rest (line + 1) inWord buffer words)
          | '\\' :: rest =>
              match consumeNewline rest with
              | some remaining => scanValue fuel filename .unquoted remaining (line + 1)
                  inWord buffer words
              | none =>
                  match rest with
                  | [] => .error { filename, line, detail := "lone \\ (backslash) at end of file" }
                  | c :: remaining =>
                      scanValue fuel filename .unquoted remaining line true (c :: buffer) words
          | c :: rest =>
              if isHorizontal c then
                let (inWord', buffer', words') := stash inWord buffer words
                scanValue fuel filename .unquoted rest line inWord' buffer' words'
              else if c == '\'' then
                scanValue fuel filename .single rest line true buffer words
              else if c == '"' then
                scanValue fuel filename .double rest line true buffer words
              else
                scanValue fuel filename .unquoted rest line true (c :: buffer) words
      | .single =>
          match chars with
          | [] => .error { filename, line, detail := "unterminated quote" }
          | '\'' :: rest => scanValue fuel filename .unquoted rest line inWord buffer words
          | _ =>
              match consumeNewline chars with
              | some remaining =>
                  scanValue fuel filename .single remaining (line + 1) true ('\n' :: buffer) words
              | none =>
                  match chars with
                  | c :: rest => scanValue fuel filename .single rest line true (c :: buffer) words
                  | [] => .error { filename, line, detail := "unterminated quote" }
      | .double =>
          match chars with
          | [] => .error { filename, line, detail := "unterminated quote" }
          | '"' :: rest => scanValue fuel filename .unquoted rest line inWord buffer words
          | '\\' :: rest =>
              match consumeNewline rest with
              | some remaining =>
                  scanValue fuel filename .double remaining (line + 1) true buffer words
              | none =>
                  match rest with
                  | c :: remaining =>
                      if c == '$' || c == '`' || c == '"' || c == '\\' then
                        scanValue fuel filename .double remaining line true (c :: buffer) words
                      else
                        scanValue fuel filename .double (c :: remaining) line true ('\\' :: buffer) words
                  | [] => .error { filename, line, detail := "unterminated quote" }
          | _ =>
              match consumeNewline chars with
              | some remaining =>
                  scanValue fuel filename .double remaining (line + 1) true ('\n' :: buffer) words
              | none =>
                  match chars with
                  | c :: rest => scanValue fuel filename .double rest line true (c :: buffer) words
                  | [] => .error { filename, line, detail := "unterminated quote" }

private def takeKey (chars : List Char) (buffer : List Char) :
    String × List Char :=
  match chars with
  | c :: rest =>
      if isIdentCont c then takeKey rest (c :: buffer)
      else (String.ofList buffer.reverse, chars)
  | [] => (String.ofList buffer.reverse, [])

mutual
  private def skipComment (fuel : Nat) (filename : String) (chars : List Char) (line : Nat)
      (table : Table) : Except Error Table :=
    match fuel with
    | 0 => .error { filename, line, detail := "configuration parser fuel exhausted" }
    | fuel + 1 =>
        match chars with
        | [] => .ok table
        | '\n' :: rest => parseFile fuel filename rest (line + 1) table
        | _ :: rest => skipComment fuel filename rest line table

  private def parseBinding (fuel : Nat) (filename : String) (chars : List Char) (line : Nat)
      (table : Table) : Except Error Table :=
    match fuel with
    | 0 => .error { filename, line, detail := "configuration parser fuel exhausted" }
    | fuel + 1 =>
        let (key, afterKey) := takeKey chars []
        let afterWhitespace := consumeHorizontal afterKey
        match afterWhitespace with
        | '=' :: rest =>
            match scanValue (rest.length + 1) filename .unquoted rest line false [] [] with
            | .error error => .error error
            | .ok result =>
                parseFile fuel filename result.remaining result.line
                  (addBinding table key result.words)
        | _ => .error { filename, line, detail := "ill-formed line" }

  private def parseFile (fuel : Nat) (filename : String) (chars : List Char) (line : Nat)
      (table : Table) : Except Error Table :=
    match fuel with
    | 0 => .error { filename, line, detail := "configuration parser fuel exhausted" }
    | fuel + 1 =>
        match chars with
        | [] => .ok table
        | '#' :: rest => skipComment fuel filename rest line table
        | c :: _ =>
            let afterWhitespace :=
              if isHorizontal c then consumeHorizontal chars else chars
            match afterWhitespace with
            | [] => .error { filename, line, detail := "ill-formed line" }
            | '#' :: _ => .error { filename, line, detail := "ill-formed line" }
            | first :: _ =>
                if isIdentStart first then parseBinding fuel filename afterWhitespace line table
                else .error { filename, line, detail := "ill-formed line" }
end

/-- Parse a configuration file's contents with the supplied filename for
    diagnostics. -/
def parse (filename contents : String) : Except Error Table :=
  parseFile (contents.toList.length + 1) filename contents.toList 1 {}

/-- Read and parse a configuration file.  Filesystem failures remain `IO`
    errors; lexical failures are returned as the source-shaped `Error`. -/
def read_config_file (filename : String) : IO (Except Error Table) := do
  try
    let contents ← IO.FS.readFile (System.FilePath.mk filename)
    pure (parse filename contents)
  catch error =>
    throw (IO.userError s!"{filename}: {toString error}")

end LCC.Readconfig
