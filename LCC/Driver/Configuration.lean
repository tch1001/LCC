/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Configuration.ml`.

  The OCaml driver initializes process-wide configuration constants from an
  `.ini` file.  This port exposes both the target configuration record and a
  pure table-to-configuration conversion, leaving filesystem access in the
  small `loadFile` wrapper.
-/
import LCC.Lib.Readconfig

namespace LCC.Configuration

inductive response_file_style : Type where
  | Gnu
  | Diab
  | Unsupported
deriving Repr, DecidableEq, Inhabited

structure Config : Type where
  iniFileName : String := "compcert.ini"
  iniDir : String := "."
  prepro : List String := []
  asm : List String := []
  linker : List String := []
  arch : String := "x86"
  model : String := "64"
  abi : String := "standard"
  isBigEndian : Bool := false
  system : String := "linux"
  hasRuntimeLib : Bool := false
  hasStandardHeaders : Bool := false
  stdlibPath : String := ""
  asmSupportsCfi : Bool := false
  responseFileStyle : response_file_style := .Unsupported
  picSupported : Bool := false
  gnuToolchain : Bool := true
  elfTarget : Bool := true
deriving Repr, Inhabited

structure Error : Type where
  detail : String
deriving Repr, DecidableEq, Inhabited

def Error.message (error : Error) : String := error.detail

private def badConfig (key : String) (values : List String) : Except Error α :=
  .error { detail := s!"invalid value `{String.intercalate " " values}` for configuration option `{key}`" }

private def getConfig (table : Readconfig.Table) (key : String) : Except Error (List String) :=
  match Readconfig.key_val table key with
  | some values => .ok values
  | none => .error { detail := s!"configuration option `{key}` is not set" }

private def getConfigString (table : Readconfig.Table) (key : String) : Except Error String := do
  match ← getConfig table key with
  | [value] => pure value
  | values => badConfig key values

private def getConfigList (table : Readconfig.Table) (key : String) : Except Error (List String) := do
  match ← getConfig table key with
  | [] => badConfig key []
  | values => pure values

private def getBoolConfig (table : Readconfig.Table) (key : String) : Except Error Bool := do
  match ← getConfigString table key with
  | "true" => pure true
  | "false" => pure false
  | value => badConfig key [value]

private def isAbsolute (path : String) : Bool :=
  path.startsWith "/"

/-- The POSIX path resolution needed by CompCert's generated `.ini` files. -/
def absolutePath (base path : String) : String :=
  if isAbsolute path || base.isEmpty then path
  else if base.endsWith "/" then base ++ path
  else base ++ "/" ++ path

private def hasDirectory (path : String) : Bool :=
  path.any (fun c => c == '/')

private def toolAbsolutePath (iniDir : String) (tools : List String) : List String :=
  match tools with
  | [] => []
  | tool :: args =>
      let tool' := if hasDirectory tool then absolutePath iniDir tool else tool
      tool' :: args

private def parseArch (table : Readconfig.Table) : Except Error String := do
  let value ← getConfigString table "arch"
  if ["powerpc", "arm", "x86", "riscV", "aarch64"].contains value then
    pure value
  else
    badConfig "arch" [value]

private def parseEndianness (table : Readconfig.Table) : Except Error Bool := do
  match ← getConfigString table "endianness" with
  | "big" => pure true
  | "little" => pure false
  | value => badConfig "endianness" [value]

private def parseResponseStyle (table : Readconfig.Table) : Except Error response_file_style := do
  match ← getConfigString table "response_file_style" with
  | "unsupported" => pure .Unsupported
  | "gnu" => pure .Gnu
  | "diab" => pure .Diab
  | value => badConfig "response_file_style" [value]

private def isPathSeparator (c : Char) : Bool :=
  c == '/'

private def trimTrailingSeparators (chars : List Char) : List Char :=
  chars.reverse.dropWhile isPathSeparator |>.reverse

private def directoryOfAux (chars : List Char) (acc : List Char)
    (lastDirectory : Option (List Char)) : String :=
  match chars with
  | [] =>
      match lastDirectory with
      | some value =>
          let directory := trimTrailingSeparators value.reverse
          if directory.isEmpty then "/" else String.ofList directory
      | none => "."
  | c :: rest =>
      let acc' := c :: acc
      -- Store the characters before the separator, matching
      -- `Filename.dirname` rather than retaining the separator itself.
      let lastDirectory' := if isPathSeparator c then some acc else lastDirectory
      directoryOfAux rest acc' lastDirectory'

private def directoryOf (path : String) : String :=
  directoryOfAux (trimTrailingSeparators path.toList) [] none

/-- Search argv in the same last-match-wins manner as the OCaml `for` loop. -/
def search_argv (key : String) (argv : Array String) : Option String :=
  let rec loop (arguments : List String) (found : Option String) : Option String :=
    match arguments with
    | [] => found
    | argument :: rest =>
        match rest with
        | value :: _ => loop rest (if argument == key then some value else found)
        | [] => found
  loop (argv.toList.drop 1) none

/-- Candidate configuration paths before filesystem filtering. -/
def configCandidates (argv : Array String) (envConfig : Option String)
    (cwd exeDir : String) : List String :=
  match search_argv "-conf" argv with
  | some filename => [absolutePath cwd filename]
  | none =>
      match envConfig with
      | some filename => [filename]
      | none =>
          let iniName := match search_argv "-target" argv with
            | some target => target ++ ".ini"
            | none => "compcert.ini"
          let shareDir := absolutePath (absolutePath exeDir "..") "share"
          [ absolutePath exeDir iniName
          , absolutePath shareDir iniName
          , absolutePath (absolutePath shareDir "compcert") iniName ]

private def firstExisting (candidates : List String) : IO (Option String) := do
  match candidates with
  | [] => pure none
  | candidate :: rest =>
      try
        let _ ← (System.FilePath.mk candidate).metadata
        pure (some candidate)
      catch _ => firstExisting rest

/-- Locate the first readable candidate in CompCert's search order. -/
def locateConfigFile (argv : Array String) (envConfig : Option String)
    (cwd exeDir : String) : IO (Option String) :=
  firstExisting (configCandidates argv envConfig cwd exeDir)

/- The target defaults are the generated values in this checkout's
   `compcert.ini`/`Makefile.config` (x86-64, GNU/Linux). -/
def defaultConfig : Config :=
  { iniFileName := "compcert.ini"
    iniDir := "."
    prepro := ["gcc", "-m64", "-U__GNUC__", "-U__SIZEOF_INT128__", "-E"]
    asm := ["gcc", "-m64", "-c"]
    linker := ["gcc", "-m64"]
    arch := "x86"
    model := "64"
    abi := "standard"
    isBigEndian := false
    system := "linux"
    hasRuntimeLib := true
    hasStandardHeaders := true
    stdlibPath := "/usr/local/lib/compcert"
    asmSupportsCfi := true
    responseFileStyle := .Gnu
    picSupported := true
    gnuToolchain := true
    elfTarget := true }

/-- Reject configurations incompatible with this build's fixed C/Asm target. -/
def validateTarget (config : Config) : Except String Unit :=
  if config.arch == "x86" && config.model == "64" && config.abi == "standard" &&
      config.system == "linux" && !config.isBigEndian then
    .ok ()
  else
    .error "this build supports only little-endian x86-64 Linux with the standard ABI"

#guard match validateTarget defaultConfig with
  | .ok () => true
  | .error _ => false
#guard match validateTarget { defaultConfig with arch := "arm" } with
  | .error _ => true
  | .ok () => false
#guard match validateTarget { defaultConfig with model := "32" } with
  | .error _ => true
  | .ok () => false
#guard match validateTarget { defaultConfig with isBigEndian := true } with
  | .error _ => true
  | .ok () => false

/-! ## Pure configuration construction -/

/-- Convert a parsed `.ini` table into the driver configuration. -/
def fromTable (iniFileName iniDir : String) (table : Readconfig.Table) :
    Except Error Config := do
  let preproRaw ← getConfigList table "prepro"
  let asmRaw ← getConfigList table "asm"
  let linkerRaw ← getConfigList table "linker"
  let preproOptions := match Readconfig.key_val table "prepro_options" with
    | some values => values
    | none => []
  let asmOptions := match Readconfig.key_val table "asm_options" with
    | some values => values
    | none => []
  let linkerOptions := match Readconfig.key_val table "linker_options" with
    | some values => values
    | none => []
  let arch ← parseArch table
  let model ← getConfigString table "model"
  let abi ← getConfigString table "abi"
  let isBigEndian ← parseEndianness table
  let system ← getConfigString table "system"
  let hasRuntimeLib ← getBoolConfig table "has_runtime_lib"
  let hasStandardHeaders ← getBoolConfig table "has_standard_headers"
  let stdlibPath ←
    if hasRuntimeLib then
      absolutePath iniDir <$> getConfigString table "stdlib_path"
    else
      pure ""
  let asmSupportsCfi ← getBoolConfig table "asm_supports_cfi"
  let picSupported ← getBoolConfig table "pic_supported"
  let responseFileStyle ← parseResponseStyle table
  pure
    { iniFileName
      iniDir
      prepro := toolAbsolutePath iniDir preproRaw ++ preproOptions
      asm := toolAbsolutePath iniDir asmRaw ++ asmOptions
      linker := toolAbsolutePath iniDir linkerRaw ++ linkerOptions
      arch
      model
      abi
      isBigEndian
      system
      hasRuntimeLib
      hasStandardHeaders
      stdlibPath
      asmSupportsCfi
      responseFileStyle
      picSupported
      gnuToolchain := system != "diab"
      elfTarget := system != "macos" && system != "cygwin" }

/-- Read and convert a configuration file. Filesystem failures remain IO
    failures; malformed or invalid configuration is returned explicitly. -/
def loadFile (filename : String) : IO (Except Error Config) := do
  match ← Readconfig.read_config_file filename with
  | .error error => pure (.error { detail := error.message })
  | .ok table => pure (fromTable filename (directoryOf filename) table)

/-- Locate and load a configuration file, leaving the source driver's fatal
    "cannot find compcert.ini" decision to the caller. -/
def loadLocated (argv : Array String) (envConfig : Option String)
    (cwd exeDir : String) : IO (Except Error Config) := do
  match ← locateConfigFile argv envConfig cwd exeDir with
  | none => pure (.error { detail := "cannot find compcert.ini configuration file" })
  | some filename => loadFile filename

/-! ## Source-shaped target aliases used by driver modules -/

def prepro : List String := defaultConfig.prepro
def asm : List String := defaultConfig.asm
def linker : List String := defaultConfig.linker
def is_big_endian : Bool := defaultConfig.isBigEndian
def has_runtime_lib : Bool := defaultConfig.hasRuntimeLib
def asm_supports_cfi : Bool := defaultConfig.asmSupportsCfi
def response_file_style_default : response_file_style := defaultConfig.responseFileStyle
def gnu_toolchain : Bool := defaultConfig.gnuToolchain
def elf_target : Bool := defaultConfig.elfTarget

#guard directoryOf "/tmp/compcert.ini" = "/tmp"
#guard directoryOf "compcert.ini" = "."
#guard directoryOf "/tmp/" = "/"
#guard absolutePath "." "tool" = "./tool"
#guard absolutePath "/cfg" "\\tool" = "/cfg/\\tool"
#guard
  configCandidates #["ccomp"] none "." "/opt/cc/bin" ==
    [ "/opt/cc/bin/compcert.ini"
    , "/opt/cc/bin/../share/compcert.ini"
    , "/opt/cc/bin/../share/compcert/compcert.ini" ]

-- `stdlib_path` is initialized before the assembler capability flags in OCaml.
#guard
  match fromTable "compcert.ini" "." {
      bindings :=
        [ ("prepro", ["cc"])
        , ("asm", ["as"])
        , ("linker", ["ld"])
        , ("arch", ["x86"])
        , ("model", ["64"])
        , ("abi", ["standard"])
        , ("endianness", ["little"])
        , ("system", ["linux"])
        , ("has_runtime_lib", ["true"])
        , ("has_standard_headers", ["true"])
        , ("asm_supports_cfi", ["invalid"])
        , ("pic_supported", ["true"])
        , ("response_file_style", ["gnu"]) ] } with
  | .error error => error.detail == "configuration option `stdlib_path` is not set"
  | .ok _ => false

-- Top-level OCaml bindings fail in source order: `pic_supported` is read
-- before `response_file_style`.
#guard
  match fromTable "compcert.ini" "." {
      bindings :=
        [ ("prepro", ["cc"])
        , ("asm", ["as"])
        , ("linker", ["ld"])
        , ("arch", ["x86"])
        , ("model", ["64"])
        , ("abi", ["standard"])
        , ("endianness", ["little"])
        , ("system", ["linux"])
        , ("has_runtime_lib", ["false"])
        , ("has_standard_headers", ["true"])
        , ("asm_supports_cfi", ["true"])
        , ("pic_supported", ["invalid"])
        , ("response_file_style", ["invalid"]) ] } with
  | .error error =>
      error.detail ==
        "invalid value `invalid` for configuration option `pic_supported`"
  | .ok _ => false

end LCC.Configuration
