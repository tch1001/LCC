/-
  LCC — Lean C Compiler
  Port of CompCert `debug/DwarfPrinter.ml` and `DwarfPrinter.mli`.

  The OCaml printer is a functor over a target module and writes to an
  `out_channel` while keeping several process-local hash tables.  This port
  makes both boundaries explicit:

  * `Target` is the typed target callback interface.  Its callbacks are pure
    strings, so the complete printer is a total `String`-producing function.
  * `printDebugIO` is the explicit handle-writing adapter for callers that
    need the source module's `out_channel` behaviour.

  Abbreviation IDs, generated labels, and all OCaml hash tables are threaded
  through `PrintState`.  The finite tree traversals use explicit fuel derived
  from Lean's structural size, so no non-structural recursion or fabricated logical
  assumptions are needed.
-/
import LCC.Common.Sections
import LCC.Debug.DwarfTypes
import LCC.Debug.DwarfUtil

namespace LCC
namespace Debug
namespace DwarfPrinter

open DwarfTypes
open DwarfUtil

/-! ## Target interface -/

/-- Typed replacement for CompCert's `DWARF_TARGET` module type.

    `label`, `sectionName`, and `symbol` return the target spelling without a
    trailing newline.  The printer owns line endings and comments. -/
structure Target : Type where
  label : Int → String
  sectionName : section_name → String
  symbol : atom → String
  comment : String
  address : String
  pointerSize : Int
  dwarfVersion : Int
  verbose : Bool := false

/-! ## Explicit printer state -/

structure PrintState : Type where
  target : Target
  output : String := ""
  nextLabel : Int := 1000000
  nextAbbrev : Int := 1
  abbrevStartAddr : Int := -1
  debugStartAddr : Int := -1
  debugStmtList : Int := -1
  debugRangesAddr : Int := -1
  abbrevMapping : List (String × Int) := []
  rangeLabels : List (Int × Int) := []
  entryLabels : List (Int × Int) := []
  locLabels : List (Int × Int) := []

abbrev PrinterM := StateM PrintState

def initialState (target : Target) : PrintState :=
  { target := target }

def emit (text : String) : PrinterM Unit :=
  modify fun st => { st with output := st.output ++ text }

def lookupInt (key : Int) : List (Int × Int) → Option Int
  | [] => none
  | (key', value) :: rest =>
      if key = key' then some value else lookupInt key rest

def insertInt (key value : Int) (entries : List (Int × Int)) :
    List (Int × Int) :=
  (key, value) :: entries.filter fun entry => entry.1 ≠ key

def lookupString (key : String) : List (String × Int) → Option Int
  | [] => none
  | (key', value) :: rest =>
      if key = key' then some value else lookupString key rest

def freshLabel : PrinterM Int := do
  let st ← get
  set { st with nextLabel := st.nextLabel + 1 }
  pure st.nextLabel

def freshAbbrev : PrinterM Int := do
  let st ← get
  set { st with nextAbbrev := st.nextAbbrev + 1 }
  pure st.nextAbbrev

def commentSuffix (target : Target) (comment : String) : String :=
  if target.verbose then " " ++ target.comment ++ " " ++ comment else ""

def printComment (comment : String) : PrinterM Unit := do
  let target := (← get).target
  if target.verbose && comment ≠ "" then
    emit ("\t" ++ target.comment ++ " " ++ comment)

def printLabel (label : Int) : PrinterM Unit := do
  let target := (← get).target
  emit (target.label label ++ ":\n")

def printSection (sec : section_name) : PrinterM Unit := do
  let target := (← get).target
  emit (target.sectionName sec ++ "\n")

/-! ## Small string/abbreviation helpers -/

def octal3 (n : Nat) : String :=
  let digits := Nat.toDigits 8 n
  String.ofList (List.replicate (3 - digits.length) '0' ++ digits)

def quoteString (value : String) : String :=
  let body := value.foldl (fun acc c =>
    if c = '"' || c = '\\' then acc ++ "\\" ++ c.toString
    else if c = '\n' then acc ++ "\\n"
    else if c = '\t' then acc ++ "\\t"
    else if c.toNat < 0x20 then acc ++ "\\" ++ octal3 c.toNat
    else acc ++ c.toString) ""
  "\"" ++ body ++ "\""

def stringOfByte (target : Target) (value : Bool) (comment : String) : String :=
  "\t.byte\t\t" ++ (if value then "0x1" else "0x0") ++
    commentSuffix target comment ++ "\n"

def abbrevUleb (target : Target) (value : Int) (comment : String) : String :=
  "\t.uleb128\t" ++ toString value ++ commentSuffix target comment ++ "\n"

def abbrevEntry (target : Target) (value : Int) (comment : String)
    (form : dw_form) : String :=
  let (formCode, formComment) := code_of_dw_form form
  abbrevUleb target value comment ++ abbrevUleb target formCode formComment

def addFileLoc (target : Target) : String :=
  abbrevEntry target 0x3a "DW_AT_decl_file" .DW_FORM_data4 ++
  abbrevEntry target 0x3b "DW_AT_decl_line" .DW_FORM_udata

def addType (target : Target) : String :=
  abbrevEntry target 0x49 "DW_AT_type" .DW_FORM_ref_addr

def addByteSize (target : Target) : String :=
  abbrevEntry target 0x0b "DW_AT_byte_size" .DW_FORM_data1

def addMemberSize (target : Target) : String :=
  abbrevEntry target 0x0b "DW_AT_byte_size" .DW_FORM_udata

def addLowPc (target : Target) : String :=
  abbrevEntry target 0x11 "DW_AT_low_pc" .DW_FORM_addr

def addDeclaration (target : Target) : String :=
  abbrevEntry target 0x3c "DW_AT_declaration" .DW_FORM_flag

def addString (target : Target) (id : Int) (comment : String) : string_const → String
  | .Simple_string _ => abbrevEntry target id comment .DW_FORM_string
  | .Offset_string _ _ => abbrevEntry target id comment .DW_FORM_strp

def addName (target : Target) : string_const → String :=
  addString target 0x3 "DW_AT_name"

def addNameOpt (target : Target) : Option string_const → String
  | none => ""
  | some value => addName target value

def addLocation (target : Target) : Option location_value → String
  | none => ""
  | some (.LocRef _) => abbrevEntry target 0x2 "DW_AT_location" .DW_FORM_data4
  | some (.LocList _) | some (.LocSymbol _) | some (.LocSimple _) =>
      abbrevEntry target 0x2 "DW_AT_location" .DW_FORM_block

def addRange (target : Target) : dw_range → String
  | .Pc_pair _ _ =>
      abbrevEntry target 0x11 "DW_AT_low_pc" .DW_FORM_addr ++
      abbrevEntry target 0x12 "DW_AT_high_pc" .DW_FORM_addr
  | .Offset _ => abbrevEntry target 0x55 "DW_AT_ranges" .DW_FORM_data4
  | .Empty => ""

def addOptional (value : Option α) (f : Unit → String) : String :=
  match value with
  | none => ""
  | some _ => f ()

def abbrevStringOfEntity (target : Target) (entity : dw_entry)
    (hasSibling : Bool) : String :=
  let hasChild := !entity.children.isEmpty
  let prologue (id : Int) (comment : String) : String :=
    abbrevUleb target id comment ++
      stringOfByte target hasChild (if hasChild then "DW_CHILDREN_yes" else "DW_CHILDREN_no") ++
      (if hasSibling then abbrevEntry target 0x1 "DW_AT_sibling" .DW_FORM_ref4 else "")
  match entity.tag with
  | .DW_TAG_array_type _ =>
      prologue 0x1 "DW_TAG_array_type" ++ addType target
  | .DW_TAG_base_type value =>
      prologue 0x24 "DW_TAG_base_type" ++ addByteSize target ++
        addOptional value.base_type_encoding (fun _ =>
          abbrevEntry target 0x3e "DW_AT_encoding" .DW_FORM_data1) ++
        addName target value.base_type_name
  | .DW_TAG_compile_unit value =>
      prologue 0x11 "DW_TAG_compile_unit" ++
        addString target 0x1b "DW_AT_comp_dir" value.compile_unit_dir ++
        addRange target value.compile_unit_range ++
        abbrevEntry target 0x13 "DW_AT_language" .DW_FORM_udata ++
        addName target value.compile_unit_name ++
        addString target 0x25 "DW_AT_producer" value.compile_unit_prod_name ++
        abbrevEntry target 0x10 "DW_AT_stmt_list" .DW_FORM_data4
  | .DW_TAG_const_type _ =>
      prologue 0x26 "DW_TAG_const_type" ++ addType target
  | .DW_TAG_enumeration_type value =>
      prologue 0x4 "DW_TAG_enumeration_type" ++
        addOptional value.enumeration_file_loc (fun _ => addFileLoc target) ++
        addByteSize target ++
        addOptional value.enumeration_declaration (fun _ => addDeclaration target) ++
        addName target value.enumeration_name
  | .DW_TAG_enumerator value =>
      prologue 0x28 "DW_TAG_enumerator" ++
        abbrevEntry target 0x1c "DW_AT_const_value" .DW_FORM_sdata ++
        addName target value.enumerator_name
  | .DW_TAG_formal_parameter value =>
      prologue 0x5 "DW_TAG_formal_parameter" ++
        addOptional value.formal_parameter_artificial (fun _ =>
          abbrevEntry target 0x34 "DW_AT_artificial" .DW_FORM_flag) ++
        addNameOpt target value.formal_parameter_name ++ addType target ++
        addOptional value.formal_parameter_variable_parameter (fun _ =>
          abbrevEntry target 0x4b "DW_AT_variable_parameter" .DW_FORM_flag) ++
        addLocation target value.formal_parameter_location
  | .DW_TAG_label _ =>
      prologue 0xa "DW_TAG_label" ++ addLowPc target ++ addName target
        (match entity.tag with | .DW_TAG_label value => value.label_name | _ => .Simple_string "")
  | .DW_TAG_lexical_block value =>
      prologue 0xb "DW_TAG_lexical_block" ++ addRange target value.lexical_block_range
  | .DW_TAG_member value =>
      prologue 0xd "DW_TAG_member" ++
        addOptional value.member_byte_size (fun _ => addByteSize target) ++
        addOptional value.member_bit_offset (fun _ =>
          abbrevEntry target 0xc "DW_AT_bit_offset" .DW_FORM_data1) ++
        addOptional value.member_bit_size (fun _ =>
          abbrevEntry target 0xd "DW_AT_bit_size" .DW_FORM_data1) ++
        addOptional value.member_declaration (fun _ => addDeclaration target) ++
        addNameOpt target value.member_name ++ addType target ++
        (match value.member_data_member_location with
        | none => ""
        | some (.DataLocBlock _) =>
            abbrevEntry target 0x38 "DW_AT_data_member_location" .DW_FORM_block
        | some (.DataLocRef _) =>
            abbrevEntry target 0x38 "DW_AT_data_member_location" .DW_FORM_ref4)
  | .DW_TAG_pointer_type _ =>
      prologue 0xf "DW_TAG_pointer_type" ++ addType target
  | .DW_TAG_structure_type value =>
      prologue 0x13 "DW_TAG_structure_type" ++
        addOptional value.structure_file_loc (fun _ => addFileLoc target) ++
        addOptional value.structure_byte_size (fun _ => addMemberSize target) ++
        addOptional value.structure_declaration (fun _ => addDeclaration target) ++
        addNameOpt target value.structure_name
  | .DW_TAG_subprogram value =>
      prologue 0x2e "DW_TAG_subprogram" ++ addFileLoc target ++
        addOptional value.subprogram_external (fun _ =>
          abbrevEntry target 0x3f "DW_AT_external" .DW_FORM_flag) ++
        addRange target value.subprogram_range ++
        addName target value.subprogram_name ++
        abbrevEntry target 0x27 "DW_AT_prototyped" .DW_FORM_flag ++
        addOptional value.subprogram_type (fun _ => addType target)
  | .DW_TAG_subrange_type value =>
      prologue 0x21 "DW_TAG_subrange_type" ++ addType target ++
        (match value.subrange_upper_bound with
        | none => ""
        | some (.BoundConst _) =>
            abbrevEntry target 0x2f "DW_AT_upper_bound" .DW_FORM_udata
        | some (.BoundRef _) =>
            abbrevEntry target 0x2f "DW_AT_upper_bound" .DW_FORM_ref4)
  | .DW_TAG_subroutine_type value =>
      prologue 0x15 "DW_TAG_subroutine_type" ++
        addOptional value.subroutine_type (fun _ => addType target) ++
        abbrevEntry target 0x27 "DW_AT_prototyped" .DW_FORM_flag
  | .DW_TAG_typedef value =>
      prologue 0x16 "DW_TAG_typedef" ++
        addOptional value.typedef_file_loc (fun _ => addFileLoc target) ++
        addName target value.typedef_name ++ addType target
  | .DW_TAG_union_type value =>
      prologue 0x17 "DW_TAG_union_type" ++
        addOptional value.union_file_loc (fun _ => addFileLoc target) ++
        addOptional value.union_byte_size (fun _ => addMemberSize target) ++
        addOptional value.union_declaration (fun _ => addDeclaration target) ++
        addNameOpt target value.union_name
  | .DW_TAG_unspecified_parameter value =>
      prologue 0x18 "DW_TAG_unspecified_parameter" ++
        addOptional value.unspecified_parameter_artificial (fun _ =>
          abbrevEntry target 0x34 "DW_AT_artificial" .DW_FORM_flag)
  | .DW_TAG_variable value =>
      prologue 0x34 "DW_TAG_variable" ++ addFileLoc target ++
        addOptional value.variable_declaration (fun _ => addDeclaration target) ++
        addOptional value.variable_external (fun _ =>
          abbrevEntry target 0x3f "DW_AT_external" .DW_FORM_flag) ++
        addLocation target value.variable_location ++ addName target value.variable_name ++
        addType target
  | .DW_TAG_volatile_type _ =>
      prologue 0x35 "DW_TAG_volatile_type" ++ addType target

def entryToLabel (id : Int) : PrinterM Int := do
  let st ← get
  match lookupInt id st.entryLabels with
  | some label => pure label
  | none =>
      let label ← freshLabel
      modify fun current =>
        { current with entryLabels := insertInt id label current.entryLabels }
      pure label

def locToLabel (id : Int) : PrinterM Int := do
  let st ← get
  match lookupInt id st.locLabels with
  | some label => pure label
  | none =>
      let label ← freshLabel
      modify fun current =>
        { current with locLabels := insertInt id label current.locLabels }
      pure label

def getAbbrev (entity : dw_entry) (hasSibling : Bool) : PrinterM Int := do
  let target := (← get).target
  let key := abbrevStringOfEntity target entity hasSibling
  let st ← get
  match lookupString key st.abbrevMapping with
  | some id => pure id
  | none =>
      let id ← freshAbbrev
      modify fun current =>
        { current with abbrevMapping := (key, id) :: current.abbrevMapping }
      pure id

/-! ## Finite tree traversal -/

def computeAbbrevFuel : Nat → Option Int → dw_entry → PrinterM Unit
  | 0, _, _ => pure ()
  | fuel + 1, sibling, entry => do
      let _ ← getAbbrev entry sibling.isSome
      let rec visit : List dw_entry → PrinterM Unit
        | [] => pure ()
        | child :: rest => do
            let nextSibling : Option Int :=
              match rest with
              | [] => none
              | next :: _ => some next.id
            computeAbbrevFuel fuel nextSibling child
            visit rest
      visit entry.children

def computeAbbrev (entry : dw_entry) : PrinterM Unit :=
  computeAbbrevFuel (entry_fold (fun count _ => count + 1) 0 entry + 1) none entry

/-! ## Emission primitives -/

def printLocRef (comment : String) (reference : Int) : PrinterM Unit := do
  let label ← locToLabel reference
  let target := (← get).target
  emit ("\t.4byte\t\t" ++ target.label label)
  printComment comment
  emit "\n"

def printOptValue (comment : String) (value : Option α)
    (f : String → α → PrinterM Unit) : PrinterM Unit :=
  match value with
  | none => pure ()
  | some value => f comment value

def printFlag (comment : String) (value : Bool) : PrinterM Unit := do
  let target := (← get).target
  emit (stringOfByte target value comment)

def printString (comment : String) : string_const → PrinterM Unit
  | .Simple_string value => do
      emit ("\t.asciz\t\t" ++ quoteString value)
      printComment comment
      emit "\n"
  | .Offset_string reference value =>
      printLocRef (comment ++ " " ++ quoteString value) reference

def printUleb (comment : String) (value : Int) : PrinterM Unit := do
  emit ("\t.uleb128\t" ++ toString value)
  printComment comment
  emit "\n"

def printSleb (comment : String) (value : Int) : PrinterM Unit := do
  emit ("\t.sleb128\t" ++ toString value)
  printComment comment
  emit "\n"

def printByte (comment : String) (value : Int) : PrinterM Unit := do
  emit ("\t.byte\t\t0x" ++ String.ofList (Nat.toDigits 16 value.toNat))
  printComment comment
  emit "\n"

def print2Byte (comment : String) (value : Int) : PrinterM Unit := do
  emit ("\t.2byte\t\t0x" ++ String.ofList (Nat.toDigits 16 value.toNat))
  printComment comment
  emit "\n"

def printRef (comment : String) (reference : Int) : PrinterM Unit := do
  let label ← entryToLabel reference
  let target := (← get).target
  emit ("\t.4byte\t\t" ++ target.label label)
  printComment comment
  emit "\n"

def printFileLoc : Option file_loc → PrinterM Unit
  | none => pure ()
  | some (.Diab_file_loc file line) => do
      let target := (← get).target
      emit ("\t.4byte\t\t" ++ target.label file)
      printComment "DW_AT_decl_file"
      emit "\n"
      printUleb "DW_AT_decl_line" line
  | some (.Gnu_file_loc file line) => do
      emit ("\t.4byte\t\t" ++ toString file)
      printComment "DW_AT_decl_file"
      emit "\n"
      printUleb "DW_AT_decl_line" line

def printLocExpr : location_expression → PrinterM Unit
  | .DW_OP_bregx register offset => do
      printByte "DW_OP_bregx" dw_op_bregx
      printUleb "Register number" register
      printSleb "Offset" offset.toInt
  | .DW_OP_plus_uconst value => do
      printByte "DW_OP_plus_uconst" dw_op_plus_uconst
      printUleb "Constant" value
  | .DW_OP_piece value => do
      printByte "DW_op_piece" dw_op_piece
      printUleb "Piece" value
  | .DW_OP_reg register => do
      if register < 32 then
        printByte "DW_op_reg" (dw_op_reg0 + register)
      else
        printByte "DW_op_regx" dw_op_regx
        printUleb "Register number" register

def printLoc (comment : String) : location_value → PrinterM Unit
  | .LocSymbol symbol => do
      let target := (← get).target
      printSleb comment (1 + target.pointerSize)
      printByte "" dw_op_addr
      emit ("\t" ++ target.address ++ "\t\t" ++ target.symbol symbol ++ "\n")
  | .LocSimple expression => do
      printSleb comment (size_of_loc_expr expression)
      printLocExpr expression
  | .LocList expressions => do
      let size := expressions.foldl (fun acc expression => acc + size_of_loc_expr expression) 0
      printSleb "" size
      for expression in expressions do printLocExpr expression
  | .LocRef reference => printLocRef comment reference

def printListLoc : location_value → PrinterM Unit
  | .LocSymbol symbol => do
      let target := (← get).target
      print2Byte "" (1 + target.pointerSize)
      printByte "" dw_op_addr
      emit ("\t" ++ target.address ++ "\t\t" ++ target.symbol symbol ++ "\n")
  | .LocSimple expression => do
      print2Byte "" (size_of_loc_expr expression)
      printLocExpr expression
  | .LocList expressions => do
      let size := expressions.foldl (fun acc expression => acc + size_of_loc_expr expression) 0
      print2Byte "" size
      for expression in expressions do printLocExpr expression
  | .LocRef reference => printLocRef "" reference

def printDataLocation (comment : String) : Option data_location_value → PrinterM Unit
  | none => pure ()
  | some (.DataLocBlock expression) => do
      printSleb comment (size_of_loc_expr expression)
      printLocExpr expression
  | some (.DataLocRef _) => pure ()

def printAddr (comment : String) (address : Int) : PrinterM Unit := do
  let target := (← get).target
  emit ("\t" ++ target.address ++ "\t\t" ++ target.label address)
  printComment comment
  emit "\n"

def printData4Addr (comment : String) (address : Int) : PrinterM Unit := do
  let target := (← get).target
  emit ("\t.4byte\t" ++ target.label address)
  printComment comment
  emit "\n"

/-! ## Attribute payload emission -/

def printBoundValue (comment : String) : bound_value → PrinterM Unit
  | .BoundConst value => printUleb comment value
  | .BoundRef reference => printRef comment reference

def printBaseType (value : dw_tag_base_type) : PrinterM Unit := do
  printByte "DW_AT_byte_size" value.base_type_byte_size
  match value.base_type_encoding with
  | none => pure ()
  | some encoding =>
      let code : Int := match encoding with
        | .DW_ATE_address => 0x1
        | .DW_ATE_boolean => 0x2
        | .DW_ATE_complex_float => 0x3
        | .DW_ATE_float => 0x4
        | .DW_ATE_signed => 0x5
        | .DW_ATE_signed_char => 0x6
        | .DW_ATE_unsigned => 0x7
        | .DW_ATE_unsigned_char => 0x8
      printByte "DW_AT_encoding" code
  printString "DW_AT_name" value.base_type_name

def printRange : dw_range → PrinterM Unit
  | .Pc_pair low high => do
      printAddr "DW_AT_low_pc" low
      printAddr "DW_AT_high_pc" high
  | .Offset offset => do
      let label ← freshLabel
      modify fun st => { st with rangeLabels := insertInt offset label st.rangeLabels }
      let target := (← get).target
      emit ("\t.4byte\t\t" ++ target.label label)
      printComment "DW_AT_ranges"
      emit "\n"
  | .Empty => pure ()

def printCompilationUnit (value : dw_tag_compile_unit) : PrinterM Unit := do
  printString "DW_AT_comp_dir" value.compile_unit_dir
  printRange value.compile_unit_range
  printUleb "DW_AT_language" 1
  printString "DW_AT_name" value.compile_unit_name
  printString "DW_AT_producer" value.compile_unit_prod_name
  let stmt := (← get).debugStmtList
  printData4Addr "Offset Into Abbrev. Section" stmt

def printEnumerationType (value : dw_tag_enumeration_type) : PrinterM Unit := do
  printFileLoc value.enumeration_file_loc
  printUleb "DW_AT_byte_size" value.enumeration_byte_size
  printOptValue "DW_AT_declaration" value.enumeration_declaration printFlag
  printString "DW_AT_name" value.enumeration_name

def printEnumerator (value : dw_tag_enumerator) : PrinterM Unit := do
  printSleb "DW_AT_const_value" value.enumerator_value
  printString "DW_AT_name" value.enumerator_name

def printFormalParameter (value : dw_tag_formal_parameter) : PrinterM Unit := do
  printOptValue "DW_AT_artificial" value.formal_parameter_artificial printFlag
  printOptValue "DW_AT_name" value.formal_parameter_name printString
  printRef "DW_AT_type" value.formal_parameter_type
  printOptValue "DW_AT_variable_parameter" value.formal_parameter_variable_parameter printFlag
  printOptValue "DW_AT_location" value.formal_parameter_location printLoc

def printLabelTag (value : dw_tag_label) : PrinterM Unit := do
  printRef "DW_AT_low_pc" value.label_low_pc
  printString "DW_AT_name" value.label_name

def printMember (value : dw_tag_member) : PrinterM Unit := do
  printOptValue "DW_AT_byte_size" value.member_byte_size printByte
  printOptValue "DW_AT_bit_offset" value.member_bit_offset printByte
  printOptValue "DW_AT_bit_size" value.member_bit_size printByte
  printOptValue "DW_AT_declaration" value.member_declaration printFlag
  printOptValue "DW_AT_name" value.member_name printString
  printRef "DW_AT_type" value.member_type
  printDataLocation "DW_AT_data_member_location" value.member_data_member_location

def printStructure (value : dw_tag_structure_type) : PrinterM Unit := do
  printFileLoc value.structure_file_loc
  printOptValue "DW_AT_byte_size" value.structure_byte_size printUleb
  printOptValue "DW_AT_declaration" value.structure_declaration printFlag
  printOptValue "DW_AT_name" value.structure_name printString

def printSubprogram (value : dw_tag_subprogram) : PrinterM Unit := do
  printFileLoc (some value.subprogram_file_loc)
  printOptValue "DW_AT_external" value.subprogram_external printFlag
  printRange value.subprogram_range
  printString "DW_AT_name" value.subprogram_name
  printFlag "DW_AT_prototyped" value.subprogram_prototyped
  printOptValue "DW_AT_type" value.subprogram_type printRef

def printSubrange (value : dw_tag_subrange_type) : PrinterM Unit := do
  printRef "DW_AT_type" value.subrange_type
  printOptValue "DW_AT_upper_bound" value.subrange_upper_bound printBoundValue

def printSubroutine (value : dw_tag_subroutine_type) : PrinterM Unit := do
  printOptValue "DW_AT_type" value.subroutine_type printRef
  printFlag "DW_AT_prototyped" value.subroutine_prototyped

def printTypedef (value : dw_tag_typedef) : PrinterM Unit := do
  printFileLoc value.typedef_file_loc
  printString "DW_AT_name" value.typedef_name
  printRef "DW_AT_type" value.typedef_type

def printUnionType (value : dw_tag_union_type) : PrinterM Unit := do
  printFileLoc value.union_file_loc
  printOptValue "DW_AT_byte_size" value.union_byte_size printUleb
  printOptValue "DW_AT_declaration" value.union_declaration printFlag
  printOptValue "DW_AT_name" value.union_name printString

def printVariable (value : dw_tag_variable) : PrinterM Unit := do
  printFileLoc (some value.variable_file_loc)
  printOptValue "DW_AT_declaration" value.variable_declaration printFlag
  printOptValue "DW_AT_external" value.variable_external printFlag
  printOptValue "DW_AT_location" value.variable_location printLoc
  printString "DW_AT_name" value.variable_name
  printRef "DW_AT_type" value.variable_type

def printTag (tag : dw_tag) : PrinterM Unit :=
  match tag with
  | .DW_TAG_array_type value => printRef "DW_AT_type" value.array_type
  | .DW_TAG_base_type value => printBaseType value
  | .DW_TAG_compile_unit value => printCompilationUnit value
  | .DW_TAG_const_type value => printRef "DW_AT_type" value.const_type
  | .DW_TAG_enumeration_type value => printEnumerationType value
  | .DW_TAG_enumerator value => printEnumerator value
  | .DW_TAG_formal_parameter value => printFormalParameter value
  | .DW_TAG_label value => printLabelTag value
  | .DW_TAG_lexical_block value => printRange value.lexical_block_range
  | .DW_TAG_member value => printMember value
  | .DW_TAG_pointer_type value => printRef "DW_AT_type" value.pointer_type
  | .DW_TAG_structure_type value => printStructure value
  | .DW_TAG_subprogram value => printSubprogram value
  | .DW_TAG_subrange_type value => printSubrange value
  | .DW_TAG_subroutine_type value => printSubroutine value
  | .DW_TAG_typedef value => printTypedef value
  | .DW_TAG_union_type value => printUnionType value
  | .DW_TAG_unspecified_parameter value =>
      printOptValue "DW_AT_artificial" value.unspecified_parameter_artificial printFlag
  | .DW_TAG_variable value => printVariable value
  | .DW_TAG_volatile_type value => printRef "DW_AT_type" value.volatile_type

/-! ## Entry and section emission -/

def printEntryFuel : Nat → Option Int → dw_entry → PrinterM Unit
  | 0, _, _ => pure ()
  | fuel + 1, sibling, entry => do
      let label ← entryToLabel entry.id
      printLabel label
      let abbrevId ← getAbbrev entry sibling.isSome
      let tagName := string_of_dw_tag entry.tag
      printSleb ("Abbrev [" ++ toString abbrevId ++ "] " ++ tagName) abbrevId
      match sibling with
      | none => pure ()
      | some siblingId => do
          let siblingLabel ← entryToLabel siblingId
          let start := (← get).debugStartAddr
          let target := (← get).target
          emit ("\t.4byte\t\t" ++ target.label siblingLabel ++ "-" ++
            target.label start)
          printComment "DW_AT_sibling"
          emit "\n"
      printTag entry.tag
      let rec visit : List dw_entry → PrinterM Unit
        | [] => pure ()
        | child :: rest => do
            let nextSibling : Option Int :=
              match rest with
              | [] => none
              | next :: _ => some next.id
            printEntryFuel fuel nextSibling child
            visit rest
      visit entry.children
      if !entry.children.isEmpty then printSleb "End Of Children Mark" 0

def printEntry (entry : dw_entry) : PrinterM Unit :=
  printEntryFuel (entry_fold (fun count _ => count + 1) 0 entry + 1) none entry

def printAbbrev : PrinterM Unit := do
  let st ← get
  printSection .Section_debug_abbrev
  printLabel st.abbrevStartAddr
  for (text, id) in st.abbrevMapping.reverse do
    emit ("\t.uleb128\t" ++ toString id)
    printComment "Abbreviation Code"
    emit "\n"
    emit text
    emit "\t.uleb128\t0"
    printComment "EOM(1)"
    emit "\n"
    emit "\t.uleb128\t0"
    printComment "EOM(2)"
    emit "\n"
  emit "\t.sleb128\t0"
  printComment "EOM(3)"
  emit "\n"

def printDebugInfo (start lineStart : Int) (entry : dw_entry) : PrinterM Unit := do
  modify fun st => { st with debugStartAddr := start, debugStmtList := lineStart }
  printLabel start
  let lengthStart ← freshLabel
  let debugEnd ← freshLabel
  let target := (← get).target
  emit ("\t.4byte\t\t" ++ target.label debugEnd ++ "-" ++ target.label lengthStart)
  printComment "Length of Unit"
  emit "\n"
  printLabel lengthStart
  print2Byte "DWARF version number" target.dwarfVersion
  let abbrevStart := (← get).abbrevStartAddr
  printData4Addr "Offset Into Abbrev. Section" abbrevStart
  printByte "Address Size (in bytes)" target.pointerSize
  printEntry entry
  printSleb "" 0
  printLabel debugEnd

def printLocationEntry (needsBase : Bool) (compilationLow : Int)
    (entry : location_entry) : PrinterM Unit := do
  let label ← locToLabel entry.loc_id
  printLabel label
  let target := (← get).target
  if needsBase then
    emit ("\t" ++ target.address ++ "\t\t-1\n")
    emit ("\t" ++ target.address ++ "\t\t" ++ target.label compilationLow ++ "\n")
  for (begin, finish, location) in entry.loc do
    emit ("\t" ++ target.address ++ "\t\t" ++ target.label begin ++ "-" ++
      target.label compilationLow ++ "\n")
    emit ("\t" ++ target.address ++ "\t\t" ++ target.label finish ++ "-" ++
      target.label compilationLow ++ "\n")
    printListLoc location
  emit ("\t" ++ target.address ++ "\t0\n")
  emit ("\t" ++ target.address ++ "\t0\n")

def printLocationEntryAbs (entry : location_entry) : PrinterM Unit := do
  let label ← locToLabel entry.loc_id
  printLabel label
  let target := (← get).target
  for (begin, finish, location) in entry.loc do
    emit ("\t" ++ target.address ++ "\t\t" ++ target.label begin ++ "\n")
    emit ("\t" ++ target.address ++ "\t\t" ++ target.label finish ++ "\n")
    printListLoc location
  emit ("\t" ++ target.address ++ "\t0\n")
  emit ("\t" ++ target.address ++ "\t0\n")

def printLocationList (needsBase : Bool) (entries : dw_locations) : PrinterM Unit := do
  for entry in entries do
    match entry.loc_sec_begin with
    | some sectionBegin => printLocationEntry needsBase sectionBegin entry
    | none => printLocationEntryAbs entry

def printDiabEntries (entries : diab_entries) : PrinterM Unit := do
  let abbrevStart ← freshLabel
  modify fun st => { st with abbrevStartAddr := abbrevStart }
  for entry in entries do computeAbbrev entry.diab_entry
  printAbbrev
  for entry in entries do
    let name := if entry.section_name ≠ ".text" then some entry.section_name else none
    printSection (.Section_debug_info name)
    printDebugInfo entry.start_label entry.line_label entry.diab_entry
  if entries.any (fun entry => !entry.diab_locs.isEmpty) then
    printSection .Section_debug_loc
    for entry in entries do printLocationList false entry.diab_locs

def printRangeEntry : range_entry → PrinterM Unit
  | .AddressRange ranges => do
      let target := (← get).target
      for (begin, finish) in ranges do
        emit ("\t" ++ target.address ++ "\t\t" ++ target.label begin ++ "\n")
        emit ("\t" ++ target.address ++ "\t\t" ++ target.label finish ++ "\n")
  | .OffsetRange start ranges => do
      let target := (← get).target
      for (begin, finish) in ranges do
        emit ("\t" ++ target.address ++ "\t\t" ++ target.label begin ++ "-" ++
          target.label start ++ "\n")
        emit ("\t" ++ target.address ++ "\t\t" ++ target.label finish ++ "-" ++
          target.label start ++ "\n")

def printRanges (ranges : dw_ranges) : PrinterM Unit := do
  printSection .Section_debug_ranges
  let rangeStart := (← get).debugRangesAddr
  printLabel rangeStart
  for (rangeId, rangeEntry) in ranges do
    let st ← get
    match lookupInt rangeId st.rangeLabels with
    | none => pure ()
    | some label => do
        printLabel label
        printRangeEntry rangeEntry
        let target := (← get).target
        emit ("\t" ++ target.address ++ "\t0\n")
        emit ("\t" ++ target.address ++ "\t0\n")

def insertStringPair (pair : Int × String) : List (Int × String) → List (Int × String)
  | [] => [pair]
  | head :: tail =>
      if pair.1 ≤ head.1 then pair :: head :: tail
      else head :: insertStringPair pair tail

def sortStringPairs : List (Int × String) → List (Int × String)
  | [] => []
  | head :: tail => insertStringPair head (sortStringPairs tail)

def printGnuEntries (entries : gnu_entries) : PrinterM Unit := do
  computeAbbrev entries.gnu_entry
  let lineStart ← freshLabel
  let start ← freshLabel
  let abbrevStart ← freshLabel
  let rangeLabel ← freshLabel
  modify fun st => { st with abbrevStartAddr := abbrevStart, debugRangesAddr := rangeLabel }
  printSection (.Section_debug_info none)
  printDebugInfo start lineStart entries.gnu_entry
  printAbbrev
  if !entries.gnu_locs.isEmpty then
    printSection .Section_debug_loc
    printLocationList entries.several_secs entries.gnu_locs
  if !entries.range_table.isEmpty then printRanges entries.range_table
  printSection (.Section_debug_line none)
  printLabel lineStart
  if !entries.string_table.isEmpty then
    printSection .Section_debug_str
    for (id, value) in sortStringPairs entries.string_table do
      let label ← locToLabel id
      printLabel label
      emit ("\t.asciz\t\t" ++ quoteString value ++ "\n")

/-! ## Public entry points -/

def printDebugM (debug : debug_entries) : PrinterM Unit := do
  modify fun st =>
    { st with
      abbrevMapping := []
      rangeLabels := []
      entryLabels := []
      locLabels := [] }
  match debug with
  | .Diab entries => printDiabEntries entries
  | .Gnu entries => printGnuEntries entries

/-- Pure-string counterpart of CompCert's `print_debug`. -/
def printDebug (target : Target) (debug : debug_entries) : String :=
  let (_, state) := (printDebugM debug).run (initialState target)
  state.output

/-! Source-style snake_case aliases. -/

def print_debug (target : Target) (debug : debug_entries) : String :=
  printDebug target debug

/-- Explicit `IO` adapter for callers that own an output handle. -/
def printDebugIO (target : Target) (handle : IO.FS.Handle)
    (debug : debug_entries) : IO Unit :=
  handle.putStr (printDebug target debug)

end DwarfPrinter
end Debug
end LCC
