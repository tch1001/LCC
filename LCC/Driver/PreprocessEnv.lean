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

/-- The spelled names in all lines `#include`, with their delimiters, also
    in groups that will be skipped. -/
def included (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    let trim (s : String) := s.trimAscii.toString
    let line := trim line
    if !line.startsWith "#" then none else
    let rest := trim (line.drop 1).toString
    if !rest.startsWith "include" then none else
    let rest := trim (rest.drop 7).toString
    if rest.startsWith "<" then some ((rest.splitOn ">").head! ++ ">")
    else if rest.startsWith "\"" then
      ((rest.splitOn "\"")[1]?).map fun name => "\"" ++ name ++ "\""
    else none

/-- The first directory with this file. -/
def find (dirs : List System.FilePath) (name : String) : IO (Option System.FilePath) :=
  dirs.findSomeM? fun dir => do
    let path := dir / name
    return if ← path.pathExists then some path else none

/-- Read headers until no included name is new. The work list has a name with
    the directory of the file that includes it. A header that does not exist
    is left out. The key of a header is the spelled name, so one name cannot
    stand for two files. -/
partial def collect (dirs : List System.FilePath) :
    List (String × System.FilePath) → List (String × System.FilePath × String) → IO Headers
  | [], seen => return seen.reverse.map fun (name, _, text) => (name, text)
  | (name, dir) :: todo, seen => do
    let file := ((name.drop 1).dropEnd 1).toString
    let some path ← find (if name.startsWith "\"" then dir :: dirs else dirs) file
      | collect dirs todo seen
    match seen.lookup name with
    | some (old, _) =>
      if (← IO.FS.realPath old) != (← IO.FS.realPath path) then
        throw (IO.userError s!"{name} stands for {old} and {path}")
      collect dirs todo seen
    | none =>
      let text ← IO.FS.readFile path
      let here := path.parent.getD "."
      collect dirs ((included text).map (·, here) ++ todo) ((name, path, text) :: seen)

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
  let headers ← collect dirs ((included source).map (·, here)) []
  return { predefined := [], macros, headers, fuel := 1000000 }

end LCC.Driver.Preprocess
