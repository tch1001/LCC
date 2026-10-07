/-
  LCC — Lean C Compiler
  Port of CompCert `export/ExportBase.ml`.

  The OCaml exporter writes through `Format` and consults mutable atom tables.
  This port returns the generated Coq text and takes the atom-name function
  explicitly, so export output is deterministic and usable from pure code.
-/
import LCC.Common.AST
import LCC.Common.Values
import LCC.Driver.Configuration
import LCC.Driver.Version

namespace LCC
namespace ExportBase

/-! ## Small text combinators -/

def join (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ join sep xs

def printOption (f : α → String) : Option α → String
  | none => "None"
  | some x => "(Some " ++ f x ++ ")"

def printPair (f : α → String) (g : β → String) (p : α × β) : String :=
  "(" ++ f p.1 ++ ", " ++ g p.2 ++ ")"

def printList (f : α → String) : List α → String
  | [] => "nil"
  | xs => "(" ++ join " :: " (xs.map f) ++ " :: nil)"

/-! ## Numbers and strings -/

private def parenthesizeNegative (n : Int) : String :=
  if n < 0 then "(" ++ toString n ++ ")" else toString n

def coqint (n : Int32) : String :=
  "(Int.repr " ++ parenthesizeNegative (I32.signed n) ++ ")"

def coqptrofs (n : Ptrofs) : String :=
  "(Ptrofs.repr " ++ toString (I64.unsigned n) ++ ")"

def coqint64 (n : Int64) : String :=
  "(Int64.repr " ++ parenthesizeNegative (I64.signed n) ++ ")"

def coqfloat (n : Float) : String :=
  "(Float.of_bits " ++ coqint64 (Float.to_bits n) ++ ")"

def coqsingle (n : Float32') : String :=
  "(Float32.of_bits " ++ coqint (Float32'.to_bits n) ++ ")"

def positive (n : Pos) : String := toString n.toNat ++ "%positive"

def coqN (n : Nat) : String := toString n ++ "%N"

def coqZ (n : Int) : String :=
  if n < 0 then "(" ++ toString n ++ ")" else toString n

private def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ => s!"{c}"

def coqString (s : String) : String :=
  "\"" ++ (s.toList.map escapeChar).foldl (· ++ ·) "" ++ "\""

/-! ## Identifier names -/

private def sanitizeChar (c : Char) : Option Char :=
  if c.isAlphanum || c = '_' then some c
  else if c = ' ' || c = '$' then some '_'
  else none

def sanitize (s : String) : Option String := do
  let chars ← s.toList.mapM sanitizeChar
  if chars.isEmpty then some "empty_ident" else some ("_" ++ String.ofList chars)

def ident (atom : Ident → String) (id : Ident) : String :=
  match sanitize (atom id) with
  | some s => s
  | none => positive id

/-- Pure replacement for `ExportBase.temp_names`.  Entries associate a
    compiler-generated identifier with the Coq name emitted for it. -/
abbrev TemporaryNames := List (Ident × String)

def findTemporaryName : TemporaryNames → Ident → Option String
  | [], _ => none
  | (candidate, name) :: rest, id =>
      if candidate == id then some name else findTemporaryName rest id

/-- `ExportBase.name_temporary`'s spelling, relative to the value returned by
    `Camlcoq.first_unused_ident`. -/
def generatedTemporaryName (firstUnused id : Ident) : String :=
  let displacement := Int.ofNat id.toNat - Int.ofNat firstUnused.toNat + 1
  "_t'" ++ toString displacement

/-- `ExportBase.ident` with an explicit pure temporary-name table.  Atom names
    retain priority, including the positive fallback for unsanitizable atoms. -/
def identWithTemporaries (atom : Ident → String) (temporaries : TemporaryNames)
    (id : Ident) : String :=
  match sanitize (atom id) with
  | some name => name
  | none => (findTemporaryName temporaries id).getD (positive id)

/-- Pure `ExportBase.name_temporary`.  The source atom table is represented by
    its finite identifier list, and the mutable temporary table by the result. -/
def nameTemporary (sourceIdentifiers : List Ident) (firstUnused id : Ident)
    (temporaries : TemporaryNames) : TemporaryNames :=
  if sourceIdentifiers.any (fun sourceId => sourceId == id) ||
      (findTemporaryName temporaries id).isSome then
    temporaries
  else
    (id, generatedTemporaryName firstUnused id) :: temporaries

def nameOptionalTemporary (sourceIdentifiers : List Ident) (firstUnused : Ident)
    (temporaries : TemporaryNames) : Option Ident → TemporaryNames
  | none => temporaries
  | some id => nameTemporary sourceIdentifiers firstUnused id temporaries

/-! Source-name aliases retained for mechanical correspondence. -/

abbrev name_temporary := nameTemporary
abbrev name_opt_temporary := nameOptionalTemporary

/-! ## AST names and external functions -/

def asttype : Typ → String
  | .Tint => "AST.Tint"
  | .Tfloat => "AST.Tfloat"
  | .Tlong => "AST.Tlong"
  | .Tsingle => "AST.Tsingle"
  | .Tany32 => "AST.Tany32"
  | .Tany64 => "AST.Tany64"

def astxtype : Xtype → String
  | .Xbool => "AST.Xbool"
  | .Xint8signed => "AST.Xint8signed"
  | .Xint8unsigned => "AST.Xint8unsigned"
  | .Xint16signed => "AST.Xint16signed"
  | .Xint16unsigned => "AST.Xint16unsigned"
  | .Xint => "AST.Xint"
  | .Xfloat => "AST.Xfloat"
  | .Xlong => "AST.Xlong"
  | .Xsingle => "AST.Xsingle"
  | .Xptr => "AST.Xptr"
  | .Xany32 => "AST.Xany32"
  | .Xany64 => "AST.Xany64"
  | .Xvoid => "AST.Xvoid"

def nameOfChunk : MemoryChunk → String
  | .Mbool => "Mbool"
  | .Mint8signed => "Mint8signed"
  | .Mint8unsigned => "Mint8unsigned"
  | .Mint16signed => "Mint16signed"
  | .Mint16unsigned => "Mint16unsigned"
  | .Mint32 => "Mint32"
  | .Mint64 => "Mint64"
  | .Mfloat32 => "Mfloat32"
  | .Mfloat64 => "Mfloat64"
  | .Many32 => "Many32"
  | .Many64 => "Many64"

def callconv (cc : CallingConvention) : String :=
  if cc = cc_default then "cc_default"
  else "{|cc_vararg := " ++ printOption coqZ cc.cc_vararg ++
    "; cc_unproto := " ++ toString cc.cc_unproto ++
    "; cc_structret := " ++ toString cc.cc_structret ++ "|}"

def signature (sg : Signature) : String :=
  "(mksignature " ++ printList astxtype sg.sig_args ++ " " ++
    astxtype sg.sig_res ++ " " ++ callconv sg.sig_cc ++ ")"

def externalFunction : ExternalFunction → String
  | .EF_external name sg => "(EF_external " ++ coqString name ++ " " ++ signature sg ++ ")"
  | .EF_builtin name sg => "(EF_builtin " ++ coqString name ++ " " ++ signature sg ++ ")"
  | .EF_runtime name sg => "(EF_runtime " ++ coqString name ++ " " ++ signature sg ++ ")"
  | .EF_vload chunk => "(EF_vload " ++ nameOfChunk chunk ++ ")"
  | .EF_vstore chunk => "(EF_vstore " ++ nameOfChunk chunk ++ ")"
  | .EF_malloc => "EF_malloc"
  | .EF_free => "EF_free"
  | .EF_memcpy sz al => "(EF_memcpy " ++ coqZ sz ++ " " ++ coqZ al ++ ")"
  | .EF_annot kind text targs =>
      "(EF_annot " ++ positive kind ++ " " ++ coqString text ++ " " ++
        printList asttype targs ++ ")"
  | .EF_annot_val kind text targ =>
      "(EF_annot_val " ++ positive kind ++ " " ++ coqString text ++ " " ++
        asttype targ ++ ")"
  | .EF_debug kind text targs =>
      "(EF_debug " ++ positive kind ++ " " ++ positive text ++ " " ++
        printList asttype targs ++ ")"
  | .EF_inline_asm text sg clobbers =>
      "(EF_inline_asm " ++ coqString text ++ " " ++ signature sg ++ " " ++
        printList coqString clobbers ++ ")"

/-! ## Global values -/

def initData (atom : Ident → String) : InitData → String
  | .Init_int8 n => "Init_int8 " ++ coqint n
  | .Init_int16 n => "Init_int16 " ++ coqint n
  | .Init_int32 n => "Init_int32 " ++ coqint n
  | .Init_int64 n => "Init_int64 " ++ coqint64 n
  | .Init_float32 n => "Init_float32 " ++ coqsingle n
  | .Init_float64 n => "Init_float64 " ++ coqfloat n
  | .Init_space n => "Init_space " ++ coqZ n
  | .Init_addrof id ofs => "Init_addrof " ++ ident atom id ++ " " ++ coqptrofs ofs

def printVariable (atom : Ident → String) (printInfo : α → String)
    (id : Ident) (v : Globvar α) : String :=
  "Definition v" ++ ident atom id ++ " := {|\n" ++
    "  gvar_info := " ++ printInfo v.gvar_info ++ ";\n" ++
    "  gvar_init := " ++ printList (initData atom) v.gvar_init ++ ";\n" ++
    "  gvar_readonly := " ++ toString v.gvar_readonly ++ ";\n" ++
    "  gvar_volatile := " ++ toString v.gvar_volatile ++ "\n" ++
    "|}.\n\n"

def val : Val → String
  | .Vundef => "Vundef"
  | .Vint i => "(Vint " ++ coqint i ++ ")"
  | .Vlong l => "(Vlong " ++ coqint64 l ++ ")"
  | .Vfloat f => "(Vfloat " ++ coqfloat f ++ ")"
  | .Vsingle f => "(Vsingle " ++ coqsingle f ++ ")"
  | .Vptr b ofs => "(Vptr " ++ positive b ++ " " ++ coqptrofs ofs ++ ")"

/-! ## Run metadata and identifier definitions -/

structure GenInfo where
  sourceFile : String
  normalized : Option Bool := none
  version : String := Version.version
  buildNumber : String := Version.buildnr
  tag : String := Version.tag
  branch : String := Version.branch
  arch : String := Configuration.defaultConfig.arch
  model : String := Configuration.defaultConfig.model
  abi : String := Configuration.defaultConfig.abi
  bitsize : Nat := if Archi.ptr64 then 64 else 32
  bigEndian : Bool := Archi.big_endian

def printGenInfo (info : GenInfo) : String :=
  "Module Info.\n" ++
  "Definition version := " ++ coqString info.version ++ ".\n" ++
  "Definition build_number := " ++ coqString info.buildNumber ++ ".\n" ++
  "Definition build_tag := " ++ coqString info.tag ++ ".\n" ++
  "Definition build_branch := " ++ coqString info.branch ++ ".\n" ++
  "Definition arch := " ++ coqString info.arch ++ ".\n" ++
  "Definition model := " ++ coqString info.model ++ ".\n" ++
  "Definition abi := " ++ coqString info.abi ++ ".\n" ++
  "Definition bitsize := " ++ toString info.bitsize ++ ".\n" ++
  "Definition big_endian := " ++ toString info.bigEndian ++ ".\n" ++
  "Definition source_file := " ++ coqString info.sourceFile ++ ".\n" ++
  (match info.normalized with
   | none => ""
   | some b => "Definition normalized := " ++ toString b ++ ".\n") ++
  "End Info.\n\n"

def defineIdentifiers (atom : Ident → String) (ids : List (Ident × String)) : String :=
  ids.map (fun (id, name) =>
    match sanitize name with
    | some safe =>
        if atom id == name then
          "Definition " ++ safe ++ " : ident := $\"" ++ name ++ "\".\n"
        else
          "Definition " ++ safe ++ " : ident := " ++ positive id ++ ".\n"
    | none => "") |>.foldl (· ++ ·) ""

/-- Emit `ExportBase.temp_names` after source atoms, sorted lexicographically
    by generated name as in `iter_hashtbl_sorted`. -/
def defineTemporaryIdentifiers (temporaries : TemporaryNames) : String :=
  let sorted := temporaries.mergeSort fun left right => decide (left.2 ≤ right.2)
  sorted.map (fun (id, name) =>
    "Definition " ++ name ++ " : ident := " ++ positive id ++ ".\n")
    |>.foldl (· ++ ·) ""

def defineIdentifiersWithTemporaries (atom : Ident → String)
    (ids : List (Ident × String)) (temporaries : TemporaryNames) : String :=
  defineIdentifiers atom ids ++ defineTemporaryIdentifiers temporaries

/-! ## Focused contracts -/

#guard coqint (I32.repr (-1)) == "(Int.repr (-1))"
#guard coqptrofs (I64.repr (-1)) == "(Ptrofs.repr 18446744073709551615)"
#guard coqint64 (I64.repr (-1)) == "(Int64.repr (-1))"
#guard initData (fun _ => "target")
    (.Init_addrof (Pos.ofNat 1) (I64.repr (-4))) ==
  "Init_addrof _target (Ptrofs.repr 18446744073709551612)"
#guard generatedTemporaryName (Pos.ofNat 128) (Pos.ofNat 128) == "_t'1"
#guard generatedTemporaryName (Pos.ofNat 128) (Pos.ofNat 137) == "_t'10"
#guard identWithTemporaries (fun _ => "#")
    [(Pos.ofNat 128, "_t'1")] (Pos.ofNat 128) == "_t'1"
#guard nameTemporary [Pos.ofNat 128] (Pos.ofNat 128) (Pos.ofNat 128) [] == []
#guard nameTemporary [] (Pos.ofNat 128) (Pos.ofNat 128) [] ==
  [(Pos.ofNat 128, "_t'1")]
#guard defineTemporaryIdentifiers
    [(Pos.ofNat 129, "_t'2"), (Pos.ofNat 137, "_t'10")] ==
  "Definition _t'10 : ident := 137%positive.\n" ++
  "Definition _t'2 : ident := 129%positive.\n"

end ExportBase
end LCC
