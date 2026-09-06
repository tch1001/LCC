/-
  LCC — Lean C Compiler
  Port of `lib/Printlines.ml`.

  CompCert keeps a mutable binary-channel cursor for source-line directives.
  Lean stores the file contents and threads the cursor explicitly.  The
  observable `copy` operation therefore returns both the copied text and the
  updated buffer; this preserves the OCaml line semantics without hidden
  mutation.
-/

namespace LCC.Printlines

/-- An opened source file and its current beginning-of-line position. -/
structure Filebuf : Type where
  content : List Char
  offset : Nat := 0
  lineno : Nat := 1
  deriving Repr

/-- Construct a buffer directly from text (useful for pure callers/tests). -/
def ofString (text : String) : Filebuf :=
  { content := text.toList }

/-- Open a source file in binary-equivalent text mode. -/
def openfile (path : String) : IO Filebuf := do
  let text ← IO.FS.readFile (System.FilePath.mk path)
  pure (ofString text)

/-- Closing is a no-op because the Lean buffer owns immutable text. -/
def close (_b : Filebuf) : IO Unit := pure ()

private def seekLine : List Char → Nat → Nat → Nat → Option Nat
  | chars, pos, line, dest =>
      if line == dest then
        some pos
      else
        match chars with
        | [] => none
        | c :: rest =>
            seekLine rest (pos + 1)
              (if c == '\n' then line + 1 else line) dest
termination_by chars => chars.length

private def seekForward : List Char → Nat → Nat → Nat → Option Nat
  | chars, pos, line, dest =>
      if line == dest then
        some pos
      else
        match chars with
        | [] => none
        | c :: rest =>
            seekForward rest (pos + 1)
              (if c == '\n' then line + 1 else line) dest
termination_by chars => chars.length

/-- Position at the beginning of a later line. -/
def forward (b : Filebuf) (dest : Nat) : Option Filebuf :=
  if dest < b.lineno then
    none
  else
    match seekForward (b.content.drop b.offset) b.offset b.lineno dest with
    | some offset => some { b with offset, lineno := dest }
    | none => none

/-- Position at the beginning of an earlier line. -/
def backward (b : Filebuf) (dest : Nat) : Option Filebuf :=
  if dest < 1 || b.lineno ≤ dest then
    none
  else
    match seekLine b.content 0 1 dest with
    | some offset => some { b with offset, lineno := dest }
    | none => none

/-- Move to an absolute line number, returning `none` when it does not exist. -/
def move (b : Filebuf) (dest : Nat) : Option Filebuf :=
  if dest ≥ b.lineno then forward b dest else backward b dest

private def prependString (s : String) (acc : List Char) : List Char :=
  s.toList.reverse ++ acc

private def copyLoop : Filebuf → List Char → String → Nat → List Char →
    String × Filebuf
  | b, rest, pref, last, acc =>
      if b.lineno > last then
        (String.ofList acc.reverse, b)
      else
        match rest with
        | [] =>
            (String.ofList ('\n' :: acc).reverse,
              { b with offset := b.content.length })
        | c :: tail =>
            if c == '\n' then
              let nextLine := b.lineno + 1
              let nextB := { b with offset := b.offset + 1, lineno := nextLine }
              let nextAcc :=
                if nextLine ≤ last then prependString pref ('\n' :: acc)
                else '\n' :: acc
              copyLoop nextB tail pref last nextAcc
            else
              let out := if c == '\r' || c == '\x0b' || c == '\x0c' then ' ' else c
              copyLoop { b with offset := b.offset + 1 } tail pref last (out :: acc)
termination_by _ rest _ _ _ => rest.length

/--
  Copy lines `first` through `last`, inclusive, prefixing every line with
  `pref`.  The result is the emitted text and the advanced file buffer.

  As in CompCert, reaching EOF while copying a selected line emits a final
  newline.  Failure to position at `first` returns `none`.
-/
def copy (pref : String) (b : Filebuf) (first last : Nat) :
    Option (String × Filebuf) :=
  match move b first with
  | none => none
  | some positioned =>
      some (copyLoop positioned (positioned.content.drop positioned.offset)
        pref last (prependString pref []))

/-! ## Focused executable checks -/

#guard (ofString "a\nb").lineno = 1
#guard (move (ofString "a\nb") 2).isSome
#guard !(move (ofString "a\nb") 3).isSome

end LCC.Printlines
