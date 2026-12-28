/-
  The environment of the checked preprocessor for a file, read from the
  installed host preprocessor: its predefined macros and the text of every
  header that the file can include. This is input for the theorems about raw
  text, which speak about the text under the given environment. Nothing here
  is trusted to find the right files: a wrong header gives other tokens than
  the output of the host preprocessor, and `Preprocess.validate` refuses it.
-/
import LCC.Cparser.Preprocess.Validate
import LCC.Driver.Frontend

namespace LCC.Driver.Preprocess

open Cparser.Preprocess (Env Headers definitions)

private def trim (s : String) : String := s.trimAscii.toString

/-- The spelled name after a directive with this keyword, with its delimiters. -/
def argument (keyword line : String) : Option String :=
  let line := trim line
  if !line.startsWith "#" then none else
  let rest := trim (line.drop 1).toString
  if !rest.startsWith keyword then none else
  let rest := trim (rest.drop keyword.length).toString
  if rest.startsWith "<" then some ((rest.splitOn ">").head! ++ ">")
  else if rest.startsWith "\"" then
    ((rest.splitOn "\"")[1]?).map fun name => "\"" ++ name ++ "\""
  else none

/-- The names in all lines `#include`, also in groups that will be skipped. -/
def included (text : String) : List String := (text.splitOn "\n").filterMap (argument "include")

/-- The first directory with this file, and the directories after it. -/
def find (name : String) : List System.FilePath → IO (Option (System.FilePath × List System.FilePath))
  | [] => return none
  | dir :: dirs => do
    let path := dir / name
    if ← path.pathExists then return some (path, dirs) else find name dirs

/-- `#include_next` is not C. It takes the header from the directories after
    that of the file, so it is an `#include` of the full path of that header,
    and the environment has it in this form. -/
def rewrite (later : List System.FilePath) (text : String) : IO String := do
  let lines ← (text.splitOn "\n").mapM fun line => do
    let some name := argument "include_next" line | return line
    let some (path, _) ← find ((name.drop 1).dropEnd 1).toString later | return line
    return s!"#include <{path}>"
  return "\n".intercalate lines

/-- The text of a source file. A file that is not UTF-8 is read as Latin-1.
    This is only a matter of its comments, since characters outside of ASCII
    are refused everywhere else. -/
def readText (path : System.FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile path
  return (String.fromUTF8? bytes).getD (String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat))

/-- Read headers until no included name is new. The work list has a name with
    the directory of the file that includes it. A header that does not exist
    is left out. The key of a header is the spelled name, so one name cannot
    stand for two files. The second list has the names of the files. The
    first argument bounds the number of `#include` lines that are looked at;
    beyond it there is an error, not an environment. -/
def collect (dirs : List System.FilePath) :
    Nat → List (String × System.FilePath) → List (String × System.FilePath × String) →
      IO (Headers × Headers)
  | _, [], seen => return (seen.reverse.map fun (name, _, text) => (name, text),
      seen.reverse.map fun (name, path, _) => (name, path.toString))
  | 0, _ :: _, _ => throw (IO.userError "too many #include lines in the headers")
  | bound + 1, (name, dir) :: todo, seen => do
    let file := ((name.drop 1).dropEnd 1).toString
    let some (path, later) ← find file (if name.startsWith "\"" then dir :: dirs else dirs)
      | collect dirs bound todo seen
    match seen.lookup name with
    | some (old, _) =>
      if (← IO.FS.realPath old) != (← IO.FS.realPath path) then
        throw (IO.userError s!"{name} stands for {old} and {path}")
      collect dirs bound todo seen
    | none =>
      -- A full path is found in the first directory, but its place is that of its directory.
      let later := if file.startsWith "/" then
        (dirs.dropWhile fun dir => !file.startsWith (dir.toString ++ "/")).drop 1 else later
      let text ← rewrite later (← readText path)
      let here := path.parent.getD "."
      collect dirs bound ((included text).map (·, here) ++ todo) ((name, path, text) :: seen)

/-- The directories which the host preprocessor searches, from its option
    `-v`. -/
def searchPath (log : String) : List System.FilePath :=
  let lines := (log.splitOn "\n").dropWhile (· != "#include <...> search starts here:")
  ((lines.drop 1).takeWhile (·.startsWith " ")).map fun l => ⟨l.trimAscii.toString⟩

/-- The environment for one file, with the options of the driver. -/
def environment (config : Configuration.Config) (flags : Clflags) (path source : String) : IO Env := do
  let cmd :: args := (Frontend.preprocess_command config flags path).dropLast
    | throw (IO.userError "empty preprocessing command")
  let host (option : String) : IO IO.Process.Output := do
    let out ← IO.Process.output { cmd, args := (args ++ [option, "-x", "c", "/dev/null"]).toArray }
    if out.exitCode != 0 then throw (IO.userError out.stderr)
    return out
  let some macros := definitions (← host "-dM").stdout
    | throw (IO.userError "a predefined macro of the host preprocessor is not supported")
  let dirs := searchPath (← host "-v").stderr
  let here := (System.FilePath.mk path).parent.getD "."
  let (headers, paths) ← collect dirs 1000000 ((included source).map (·, here)) []
  -- The host leaves out the directory of the file if the path has none.
  let paths := if (System.FilePath.mk path).parent.isSome then paths else
    paths.map fun (key, name) => (key, if name.startsWith "./" then (name.drop 2).toString else name)
  return { predefined := [], macros, headers, file := some path, paths, fuel := 1000000 }

end LCC.Driver.Preprocess
