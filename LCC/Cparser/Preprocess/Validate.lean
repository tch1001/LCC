/-
  Optional translation validation for externally preprocessed files. The
  candidate is untrusted. On success, only canonical text is returned for
  the frontend, so candidate locations and directives cannot affect it.
-/
import LCC.Cparser.Preprocess

namespace LCC.Cparser.Preprocess

/-- GNU line markers, after stripping whitespace. Location metadata is
    neither trusted nor transferred to the checked frontend. -/
def marker : Tokens → Bool
  | "#" :: number :: file :: flags =>
    !number.isEmpty && number.toList.all Char.isDigit &&
    file.startsWith "\"" && file.endsWith "\"" &&
    flags.all (fun flag => ["1", "2", "3", "4"].contains flag)
  | _ => false

/-- Any other directive or unsupported spelling fails. -/
def checkLines : List Tokens → Option Tokens
  | [] => some []
  | ts :: rest => do
    let body := compact ts
    if marker body then checkLines rest
    else
      guard (body.all ordinaryToken)
      return body ++ (← checkLines rest)

/-- A .i file is already preprocessed. Reject inputs changed by phases
    1–2 rather than applying those transformations a second time. -/
def candidateSpelling (candidate : String) : Option Tokens := do
  let input ← physical candidate
  guard (input == candidate.toList)
  let scanned ← scan input.length input []
  checkLines (scanned.splitOn "\n")

/-- Compare untrusted output at the level of ordered token spellings.
    On success, return canonical text for consumption by LCC. -/
def validate (env : Env) (source candidate : String) : Option String := do
  let expected ← preprocess env source
  let actual ← candidateSpelling candidate
  guard (actual == expected)
  let text := render expected
  let out ← tokens text
  guard (spellings out == expected)
  return text

end LCC.Cparser.Preprocess
