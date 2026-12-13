/- Scope report for ordinary default-flag artifacts. Each successful
   classification goes through the same pure gate as tools/CheckBinary.lean.
   Unsupported programs are counted separately from the positive baseline. -/
import LCC.X86.Binary.Check

open LCC.Binary

private def required : List String :=
  ["01","02","03","04","05","06","07","08","10","12","16","17","19","20","24","26","29","32","34"]

def main (paths : List String) : IO Unit := do
  let mut structural := 0
  let mut projected := 0
  let mut rejected := 0
  let mut seen := []
  for file in paths do
    let path := (file.dropEnd 2).toString
    let source := (System.FilePath.mk path).fileName.getD path
    let text ← IO.FS.readFile file
    let obj ← IO.FS.readBinFile (path ++ ".o")
    let exe ← IO.FS.readBinFile (path ++ ".exe")
    match checkSource file text obj exe with
    | .ok r =>
      seen := (source.take 2).toString :: seen
      match r with
      | .functions => structural := structural + 1
      | .constant _ | .call _ => projected := projected + 1
      IO.println s!"accepted {source} {repr r}"
    | .error .unsupportedOrMismatch =>
      rejected := rejected + 1
      IO.println s!"rejected {source}"
    | .error e => throw (IO.userError s!"unexpected compilation failure for {source} {repr e}")
  IO.println s!"{structural+projected}/{paths.length} accepted, {projected} projected, {rejected} rejected"
  for id in required do
    unless seen.contains id do throw (IO.userError s!"missing baseline acceptance {id}")
