/-
  Small opt-in command for the proved preprocessing path. File selection,
  CLI parsing and filesystem decoding are ordinary, unverified IO glue.
  Only files explicitly supplied on the command line are opened.
-/
import LCC.Cparser.Preprocess.Validate

open LCC.Cparser.Preprocess

namespace CheckPreprocess

private def usage : String :=
  "usage: lake env lean --run tools/check-preprocess.lean [options] source.c\n" ++
  "  --quote NAME FILE   supply FILE for #include \"NAME\"\n" ++
  "  --angle NAME FILE   supply FILE for #include <NAME>\n" ++
  "  -DNAME[=VALUE]      define a decimal or identifier macro (default 1)\n" ++
  "  -UNAME              remove a definition\n" ++
  "  --fuel N            set the maximum derivation height\n" ++
  "  --candidate FILE    also check the token spellings in FILE\n" ++
  "Outputs canonical preprocessed text. No host header search or implicit GCC macros."

private structure Config where
  source : String := ""
  candidate : Option String := none
  headers : List (String × String) := []
  predefined : List (String × Nat) := ({} : Env).predefined
  aliases : List (String × String) := []
  fuel : Nat := ({} : Env).fuel

private def decimal (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "expected unsigned decimal integer"
  unless toString n == s do throw "expected decimal integer without leading zeros"
  return n

private def macroOption (arg : String) (cfg : Config) : Except String Config := do
  let defn := arg.startsWith "-D"
  let fields := ((arg.drop 2).toString).splitOn "="
  let name :: values := fields | throw "missing macro name"
  unless macroName name do throw "unsupported macro name"
  let previous := cfg.predefined.filter (·.1 != name)
  let aliases := cfg.aliases.filter (·.1 != name)
  if !defn then
    unless values.isEmpty do throw "-U accepts a name only"
    return {cfg with predefined := previous, aliases}
  if let [alias] := values then
    if macroName alias then
      return {cfg with predefined := previous, aliases := (name, alias) :: aliases}
  let value ← match values with
    | [] => pure 1
    | [s] => decimal s
    | _ => throw "expected -DNAME or -DNAME=VALUE"
  return {cfg with predefined := (name, value) :: previous, aliases}

private def addHeader (cfg : Config) (key path : String) : Except String Config := do
  unless header [key] == some key do throw "unsupported header name"
  unless (cfg.headers.lookup key).isNone do throw "duplicate header name"
  return {cfg with headers := (key, path) :: cfg.headers}

private def parse (cfg : Config) : List String → Except String Config
  | [] => if cfg.source.isEmpty then .error usage else .ok cfg
  | "--candidate" :: path :: rest => do
    unless cfg.candidate.isNone do throw "duplicate candidate"
    parse {cfg with candidate := some path} rest
  | "--fuel" :: n :: rest => do
    parse {cfg with fuel := (← decimal n)} rest
  | "--quote" :: name :: path :: rest => do
    parse (← addHeader cfg ("\"" ++ name ++ "\"") path) rest
  | "--angle" :: name :: path :: rest => do
    parse (← addHeader cfg ("<" ++ name ++ ">") path) rest
  | opt :: rest => do
    if opt.startsWith "-D" || opt.startsWith "-U" then
      parse (← macroOption opt cfg) rest
    else if opt.startsWith "-" || !rest.isEmpty then throw usage
    else parse {cfg with source := opt} rest

def execute (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  let cfg ← match parse {} args with
    | .ok cfg => pure cfg
    | .error message => throw (IO.userError message)
  let source ← IO.FS.readFile cfg.source
  let headers ← cfg.headers.mapM fun (key, path) => do
    let text ← IO.FS.readFile path
    return (key, text)
  let env : Env := { headers, predefined := cfg.predefined, aliases := cfg.aliases, fuel := cfg.fuel }
  let result ← match cfg.candidate with
    | none => pure (run env source)
    | some path => do
      let candidate ← IO.FS.readFile path
      pure (validate env source candidate)
  let some text := result
    | throw (IO.userError "unsupported source, missing header, exhausted fuel or candidate mismatch")
  IO.print text
  return 0

end CheckPreprocess

def main (args : List String) : IO UInt32 := do
  try CheckPreprocess.execute args
  catch e =>
    IO.eprintln s!"check-preprocess: {e}"
    return 2
