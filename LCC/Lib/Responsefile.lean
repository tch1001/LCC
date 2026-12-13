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

/-! ## Round-trip domain of CompCert's GNU response-file encoding

The quote routine emits no characters for an empty argument. It also leaves
form feed unescaped while the reader treats that character as whitespace.
Both restrictions below are necessary for a general round-trip theorem. -/

/-- The local GNU writer and reader agree on these arguments. This is a
    text codec property before recursive `@file` processing by any tool. -/
def GnuArgument (arg : String) : Prop :=
  arg ≠ "" ∧ Char.ofNat 12 ∉ arg.toList

private def escapeChar (c : Char) : List Char :=
  if needsGnuEscape c then ['\\', c] else [c]

private def encodeChars (cs : List Char) := cs.flatMap escapeChar

private theorem encoded_fold (cs : List Char) (s : String) :
    (cs.foldl (fun output c =>
      output ++ if needsGnuEscape c then "\\" ++ String.singleton c
      else String.singleton c) s).toList = s.toList ++ encodeChars cs := by
  induction cs generalizing s with
  | nil => simp [encodeChars]
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    cases h : needsGnuEscape c <;>
      simp [encodeChars, escapeChar, h, String.toList_append, List.append_assoc,
        show "\\".toList = ['\\'] by rfl]

private theorem quoted_chars (arg : String) :
    (gnu_quote arg).toList = encodeChars arg.toList := by
  simp only [gnu_quote, encoded_fold, String.toList_empty, List.nil_append]

private theorem encoded_length (cs : List Char) : cs.length ≤ (encodeChars cs).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    change (c :: cs).length ≤ (escapeChar c ++ encodeChars cs).length
    cases h : needsGnuEscape c <;> simp [escapeChar, h] <;> omega

private theorem scan_char (c : Char) (hc : c ≠ Char.ofNat 12) (rest : List Char)
    (fuel : Nat) (inWord : Bool) (buf : List Char) (ws : List String) :
    scanGNU (fuel + 1) .unquoted (escapeChar c ++ rest) inWord buf ws =
      scanGNU fuel .unquoted rest true (c :: buf) ws := by
  cases he : needsGnuEscape c with
  | true =>
    rw [escapeChar, if_pos he]
    rfl
  | false =>
    rw [escapeChar, if_neg (by simp [he])]
    simp only [needsGnuEscape, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
    rcases he with ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩
    simp [scanGNU, isWhitespace, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

private theorem scan_chars (cs : List Char) (h : Char.ofNat 12 ∉ cs)
    (rest : List Char) (fuel : Nat) (inWord : Bool) (buf : List Char) (ws : List String) :
    scanGNU (cs.length + fuel) .unquoted (encodeChars cs ++ rest) inWord buf ws =
      scanGNU fuel .unquoted rest (inWord || !cs.isEmpty) (cs.reverse ++ buf) ws := by
  induction cs generalizing inWord buf with
  | nil => simp [encodeChars]
  | cons c cs ih =>
    have hc : c ≠ Char.ofNat 12 := fun he => h (by simp [he])
    have ht : Char.ofNat 12 ∉ cs := fun hm => h (List.mem_cons_of_mem _ hm)
    change scanGNU (_ + _) .unquoted ((escapeChar c ++ encodeChars cs) ++ rest)
      inWord buf ws = _
    rw [List.length_cons, Nat.succ_add, List.append_assoc, scan_char c hc, ih ht]
    simp [List.append_assoc]

private theorem scan_argument (arg : String) (h : GnuArgument arg)
    (rest : List Char) (fuel : Nat) (ws : List String) :
    scanGNU (arg.toList.length + fuel) .unquoted ((gnu_quote arg).toList ++ rest)
        false [] ws =
      scanGNU fuel .unquoted rest true arg.toList.reverse ws := by
  rw [quoted_chars, scan_chars _ h.2]
  have hn : arg.toList ≠ [] := fun eq => h.1 (String.toList_eq_nil_iff.mp eq)
  have hempty : arg.toList.isEmpty = false := by
    cases eq : arg.toList with
    | nil => contradiction
    | cons _ _ => rfl
  simp [hempty]

private theorem scan_end (fuel : Nat) (arg : String) (ws : List String) :
    scanGNU fuel .unquoted [] true arg.toList.reverse ws = ws.reverse ++ [arg] := by
  cases fuel <;> simp [scanGNU, stash]

private def encoded (args : List String) : List Char :=
  (String.intercalate " " (args.map gnu_quote)).toList

private theorem scan_arguments (args : List String) (h : ∀ arg ∈ args, GnuArgument arg)
    (ws : List String) (fuel : Nat) (enough : (encoded args).length ≤ fuel) :
    scanGNU fuel .unquoted (encoded args) false [] ws = ws.reverse ++ args := by
  induction args generalizing fuel ws with
  | nil =>
    cases fuel <;> simp [scanGNU, stash, encoded]
  | cons arg tail ih =>
    have ha := h arg List.mem_cons_self
    have hlen : arg.toList.length ≤ (gnu_quote arg).toList.length := by
      rw [quoted_chars]
      exact encoded_length _
    cases tail with
    | nil =>
      simp only [encoded, List.map_cons, List.map_nil, String.intercalate_singleton] at enough ⊢
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans hlen enough)
      simpa using (scan_argument arg ha [] r ws).trans (scan_end r arg ws)
    | cons first rest =>
      have eq : encoded (arg :: first :: rest) =
          (gnu_quote arg).toList ++ ' ' :: encoded (first :: rest) := by
        simp [encoded, String.intercalate_cons_cons, List.append_assoc,
          show " ".toList = [' '] by rfl]
      rw [eq] at enough ⊢
      rw [List.length_append, List.length_cons] at enough
      obtain ⟨r, hr, htail⟩ : ∃ r, fuel = arg.toList.length + (r + 1) ∧
          (encoded (first :: rest)).length ≤ r := by
        exact ⟨fuel - arg.toList.length - 1, by omega, by omega⟩
      rw [hr, scan_argument _ ha, scanGNU.eq_def]
      have hs := ih (fun a hm => h a (List.mem_cons_of_mem _ hm)) (arg :: ws) r htail
      simpa [isWhitespace, stash, List.append_assoc] using hs

/-- Parsing is a left inverse of the driver's GNU
    response encoder on its round-trip domain, for arbitrary Unicode strings
    including quoted whitespace, quotes and backslashes. -/
theorem parseGNU_quoted (args : List String) (h : ∀ arg ∈ args, GnuArgument arg) :
    parseGNU (String.intercalate " " (args.map gnu_quote)) = args :=
  scan_arguments args h [] ((encoded args).length + 1) (Nat.le_succ _)

end LCC.Responsefile
