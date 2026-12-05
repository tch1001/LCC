/-
  LCC — Lean C Compiler
  Port of `cparser/Cprint.ml` (CompCert's unverified C-AST pretty-printer).

  OCaml's `Format.formatter` and mutable printer flags are represented by a
  small explicit configuration and pure `String` results.  The textual
  choices (precedence, declarator parenthesization, literal escaping, and
  debug identifiers) follow the OCaml printer; line-breaking hints are
  rendered as ordinary spaces/newlines so callers get deterministic output.
-/
import LCC.Cparser.C
import LCC.Cparser.Cutil

namespace LCC.Cparser.Cprint

open LCC.C

/-- The three mutable switches in `Cprint.ml`. -/
structure Config where
  printIdentsInFull : Bool := false
  printDebugIdents : Bool := false
  printLineNumbers : Bool := false
deriving Repr, DecidableEq

def defaultConfig : Config := {}

private def joinSep (sep : String) : List String → String
  | [] => ""
  | x :: xs => xs.foldl (fun acc y => acc ++ sep ++ y) x

private def indentation (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

/-- Print an identifier using the selected Cprint debugging mode. -/
def printIdent (cfg : Config) (i : ident) : String :=
  if cfg.printDebugIdents then
    "$" ++ toString i.stamp
  else if cfg.printIdentsInFull then
    i.name ++ "$" ++ toString i.stamp
  else
    i.name

private def hexAtLeast2 (n : Int) : String :=
  let digits := Nat.toDigits 16 n.toNat
  String.ofList (List.replicate (2 - digits.length) '0' ++ digits)

private def escapedChar (c : Char) : String :=
  match c with
  | '\t' => "\\t"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '"' => "\\\""
  | '\\' => "\\\\"
  | c =>
      if c.toNat >= 32 && c.toNat <= 126 then
        String.ofList [c]
      else
        let n := c.toNat
        "\\" ++ toString (n / 64) ++ toString ((n / 8) % 8) ++
          toString (n % 8)

private def quotedString (s : String) : String :=
  "\"" ++ s.toList.foldl (fun acc c => acc ++ escapedChar c) "" ++ "\""

private def locationText (cfg : Config) (l : location) : String :=
  if cfg.printLineNumbers && l.2 >= 0 then
    "# " ++ toString l.2 ++ " " ++ quotedString l.1 ++ "\n"
  else
    ""

private def prefixOperator (op operand : String) : String :=
  let merges :=
    (op.endsWith "+" && operand.startsWith "+") ||
    (op.endsWith "-" && operand.startsWith "-") ||
    (op.endsWith "&" && operand.startsWith "&")
  op ++ (if merges then " " else "") ++ operand

/-- Print a C constant, preserving source spellings where C stores them. -/
def constWithConfig (cfg : Config) : constant → String
  | .CInt v ik text =>
      if text != "" then text else
        toString v ++ match ik with
          | .ILongLong => "LL"
          | .IULongLong => "ULL"
          | .ILong => "L"
          | .IULong => "UL"
          | .IUInt => "U"
          | _ => ""
  | .CFloat f fk =>
      (if f.hex then "0x" ++ f.intPart ++ "." ++ f.fracPart ++ "P" ++ f.exp
       else f.intPart ++ "." ++ f.fracPart ++ "E" ++ f.exp) ++
        match fk with
        | .FFloat16 => ""
        | .FFloat => "F"
        | .FLongDouble => "L"
        | .FDouble => ""
  | .CStr s => quotedString s
  | .CWStr chars _ =>
      "L\"" ++ chars.foldl (fun acc c =>
        if c >= 32 && c <= 126 && c != 34 && c != 92 then
          acc ++ String.ofList [Char.ofNat c.toNat]
        else
          acc ++ "\" \"\\x" ++ hexAtLeast2 c ++ "\" \"") "" ++ "\""
  | .CEnum i _ => printIdent cfg i

/-- Default-config constant printer, matching the OCaml module defaults. -/
def const (c : constant) : String := constWithConfig defaultConfig c

private def attrArg : attr_arg → String
  | .AIdent s => s
  | .AInt n => toString n
  | .AString s => const (.CStr s)

private def attributeText : attribute' → String
  | .AConst => "const"
  | .AVolatile => "volatile"
  | .ARestrict => "restrict"
  | .AAlignas n => "_Alignas(" ++ toString n ++ ")"
  | .Attr name [] => "__attribute__((" ++ name ++ "))"
  | .Attr name args =>
      "__attribute__((" ++ name ++ "(" ++
        joinSep ", " (args.map attrArg) ++ ")))"

private def attrText : attributes → String
  | [] => ""
  | xs => xs.foldl (fun acc a => acc ++ " " ++ attributeText a) ""

private def nameOfIkind : ikind → String
  | .IBool => "_Bool"
  | .IChar => "char"
  | .ISChar => "signed char"
  | .IUChar => "unsigned char"
  | .IInt => "int"
  | .IUInt => "unsigned int"
  | .IShort => "short"
  | .IUShort => "unsigned short"
  | .ILong => "long"
  | .IULong => "unsigned long"
  | .ILongLong => "long long"
  | .IULongLong => "unsigned long long"

private def nameOfFkind : fkind → String
  | .FFloat16 => "_Float16"
  | .FFloat => "float"
  | .FDouble => "double"
  | .FLongDouble => "long double"

/-- Public C spelling of integer kinds. -/
def name_of_ikind := nameOfIkind

/-- Public C spelling of floating-point kinds. -/
def name_of_fkind := nameOfFkind

/-- C declarator printer.  The final argument is the continuation/name. -/
def dclFuel : Nat → Config → Bool → typ → String → String
  | 0, _, _, _, n => n
  | _ + 1, _, _, .TVoid a, n => "void" ++ attrText a ++ n
  | _ + 1, _, _, .TInt k a, n => nameOfIkind k ++ attrText a ++ n
  | _ + 1, _, _, .TFloat k a, n => nameOfFkind k ++ attrText a ++ n
  | fuel + 1, cfg, ppIndication, .TPtr t a, n =>
      let n' := match t with
        -- `cparser/Cprint.ml:143` is `fprintf pp " (*%a%t)"` — no space between
        -- the parenthesis and the star.
        | .TFun .. | .TArray .. => " (*" ++ attrText a ++ n ++ ")"
        | _ => " *" ++ attrText a ++ n
      dclFuel fuel cfg ppIndication t n'
  | fuel + 1, cfg, ppIndication, .TArray t size a, n =>
      let suffix := if a.isEmpty then "[" else "[" ++ attrText a ++ " "
      let suffix := suffix ++ match size with
        | none => "]"
        | some i => toString i ++ "]"
      dclFuel fuel cfg ppIndication t (n ++ suffix)
  | fuel + 1, cfg, ppIndication, .TFun ret ps vararg a, n =>
      let args := match ps with
        | none => ""
        | some [] => if vararg then "..." else "void"
        | some (p :: rest) =>
            let first := dclFuel fuel cfg ppIndication p.2
              (" " ++ printIdent cfg p.1)
            let all := rest.foldl (fun acc q => acc ++ ", " ++
              dclFuel fuel cfg ppIndication q.2 (" " ++ printIdent cfg q.1)) first
            all ++ if vararg then ", ..." else ""
      dclFuel fuel cfg ppIndication ret (attrText a ++ n ++ "(" ++ args ++ ")")
  | _ + 1, cfg, _, .TNamed i a, n => printIdent cfg i ++ attrText a ++ n
  | _ + 1, cfg, _, .TStruct i a, n => "struct " ++ printIdent cfg i ++ attrText a ++ n
  | _ + 1, cfg, _, .TUnion i a, n => "union " ++ printIdent cfg i ++ attrText a ++ n
  | _ + 1, cfg, _, .TEnum i a, n => "enum " ++ printIdent cfg i ++ attrText a ++ n

/-- Fuel is structurally larger than every nested type, including parameter
    types.  The zero case is unreachable for inputs produced by the parser;
    it keeps this diagnostic printer total for arbitrary malformed values. -/
def dcl (cfg : Config) (ppIndication : Bool) (t : typ) (n : String) : String :=
  dclFuel 10000 cfg ppIndication t n

/-- Print a type without a declarator name. -/
def printType (cfg : Config) (t : typ) : String := dcl cfg true t ""

/-- Print a type with formatter indication suppression (same text, but kept
    as a separate API for parity with `Cprint.typ_raw`). -/
def printTypeRaw (cfg : Config) (t : typ) : String := dcl cfg false t ""

inductive Associativity where
  | LtoR
  | RtoL
  | NA
deriving DecidableEq

private def precedence : exp_desc → Nat × Associativity
  | .EConst _ => (16, .NA)
  | .ESizeof _ => (15, .RtoL)
  | .EAlignof _ => (15, .RtoL)
  | .EVar _ => (16, .NA)
  | .EBinop .Oindex .. => (16, .LtoR)
  | .ECall .. => (16, .LtoR)
  | .EUnop (.Odot _) _ | .EUnop (.Oarrow _) _ => (16, .LtoR)
  | .EUnop (.Opostincr) _ | .EUnop (.Opostdecr) _ => (16, .LtoR)
  | .EUnop (.Opreincr) _ | .EUnop (.Opredecr) _ | .EUnop (.Onot) _ |
    .EUnop (.Olognot) _ | .EUnop (.Ominus) _ | .EUnop (.Oplus) _ |
    .EUnop (.Oaddrof) _ | .EUnop (.Oderef) _ => (15, .RtoL)
  | .ECast .. | .ECompound .. => (14, .RtoL)
  | .EBinop .Omul _ _ _ | .EBinop .Odiv _ _ _ | .EBinop .Omod _ _ _ => (13, .LtoR)
  | .EBinop .Oadd _ _ _ | .EBinop .Osub _ _ _ => (12, .LtoR)
  | .EBinop .Oshl _ _ _ | .EBinop .Oshr _ _ _ => (11, .LtoR)
  | .EBinop .Olt _ _ _ | .EBinop .Ogt _ _ _ | .EBinop .Ole _ _ _ |
    .EBinop .Oge _ _ _ => (10, .LtoR)
  | .EBinop .Oeq _ _ _ | .EBinop .One _ _ _ => (9, .LtoR)
  | .EBinop .Oand .. => (8, .LtoR)
  | .EBinop .Oxor .. => (7, .LtoR)
  | .EBinop .Oor .. => (6, .LtoR)
  | .EBinop .Ologand .. => (5, .LtoR)
  | .EBinop .Ologor .. => (4, .LtoR)
  | .EConditional .. => (3, .RtoL)
  | .EBinop .Oassign _ _ _ | .EBinop .Oadd_assign _ _ _ |
    .EBinop .Osub_assign _ _ _ | .EBinop .Omul_assign _ _ _ |
    .EBinop .Odiv_assign _ _ _ | .EBinop .Omod_assign _ _ _ |
    .EBinop .Oand_assign _ _ _ | .EBinop .Oor_assign _ _ _ |
    .EBinop .Oxor_assign _ _ _ | .EBinop .Oshl_assign _ _ _ |
    .EBinop .Oshr_assign _ _ _ => (2, .RtoL)
  | .EBinop .Ocomma .. => (1, .LtoR)

mutual

  /-- Print a typed C expression with the CompCert precedence rules. -/
  def printExpFuel : Nat → Config → Nat → exp → String
    | 0, _, _, _ => ""
    | fuel + 1, cfg, prec, e =>
    let (p, assoc) := precedence e.edesc
    let (p1, p2) := if assoc = .LtoR then (p, p + 1) else (p + 1, p)
    let body := match e.edesc with
      | .EConst c => constWithConfig cfg c
      | .EVar i => printIdent cfg i
      | .ESizeof t => "sizeof(" ++ printType cfg t ++ ")"
      | .EAlignof t => "__alignof(" ++ printType cfg t ++ ")"
      | .EUnop .Ominus a => prefixOperator "-" (printExpFuel fuel cfg p a)
      | .EUnop .Oplus a => prefixOperator "+" (printExpFuel fuel cfg p a)
      | .EUnop .Olognot a => prefixOperator "!" (printExpFuel fuel cfg p a)
      | .EUnop .Onot a => prefixOperator "~" (printExpFuel fuel cfg p a)
      | .EUnop .Oderef a => prefixOperator "*" (printExpFuel fuel cfg p a)
      | .EUnop .Oaddrof a => prefixOperator "&" (printExpFuel fuel cfg p a)
      | .EUnop .Opreincr a => prefixOperator "++" (printExpFuel fuel cfg p a)
      | .EUnop .Opredecr a => prefixOperator "--" (printExpFuel fuel cfg p a)
      | .EUnop .Opostincr a => printExpFuel fuel cfg p a ++ "++"
      | .EUnop .Opostdecr a => printExpFuel fuel cfg p a ++ "--"
      | .EUnop (.Odot s) a => printExpFuel fuel cfg p a ++ "." ++ s
      | .EUnop (.Oarrow s) a => printExpFuel fuel cfg p a ++ "->" ++ s
      | .EBinop .Oadd a b _ => printExpFuel fuel cfg p1 a ++ " + " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Osub a b _ => printExpFuel fuel cfg p1 a ++ " - " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Omul a b _ => printExpFuel fuel cfg p1 a ++ " * " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Odiv a b _ => printExpFuel fuel cfg p1 a ++ " / " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Omod a b _ => printExpFuel fuel cfg p1 a ++ " % " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oand a b _ => printExpFuel fuel cfg p1 a ++ " & " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oor a b _ => printExpFuel fuel cfg p1 a ++ " | " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oxor a b _ => printExpFuel fuel cfg p1 a ++ " ^ " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oshl a b _ => printExpFuel fuel cfg p1 a ++ " << " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oshr a b _ => printExpFuel fuel cfg p1 a ++ " >> " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oeq a b _ => printExpFuel fuel cfg p1 a ++ " == " ++ printExpFuel fuel cfg p2 b
      | .EBinop .One a b _ => printExpFuel fuel cfg p1 a ++ " != " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Olt a b _ => printExpFuel fuel cfg p1 a ++ " < " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Ogt a b _ => printExpFuel fuel cfg p1 a ++ " > " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Ole a b _ => printExpFuel fuel cfg p1 a ++ " <= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oge a b _ => printExpFuel fuel cfg p1 a ++ " >= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oindex a b _ => printExpFuel fuel cfg p1 a ++ "[" ++ printExpFuel fuel cfg 0 b ++ "]"
      | .EBinop .Oassign a b _ => printExpFuel fuel cfg p1 a ++ " = " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oadd_assign a b _ => printExpFuel fuel cfg p1 a ++ " += " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Osub_assign a b _ => printExpFuel fuel cfg p1 a ++ " -= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Omul_assign a b _ => printExpFuel fuel cfg p1 a ++ " *= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Odiv_assign a b _ => printExpFuel fuel cfg p1 a ++ " /= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Omod_assign a b _ => printExpFuel fuel cfg p1 a ++ " %= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oand_assign a b _ => printExpFuel fuel cfg p1 a ++ " &= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oor_assign a b _ => printExpFuel fuel cfg p1 a ++ " |= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oxor_assign a b _ => printExpFuel fuel cfg p1 a ++ " ^= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oshl_assign a b _ => printExpFuel fuel cfg p1 a ++ " <<= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Oshr_assign a b _ => printExpFuel fuel cfg p1 a ++ " >>= " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Ocomma a b _ => printExpFuel fuel cfg p1 a ++ ", " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Ologand a b _ => printExpFuel fuel cfg p1 a ++ " && " ++ printExpFuel fuel cfg p2 b
      | .EBinop .Ologor a b _ => printExpFuel fuel cfg p1 a ++ " || " ++ printExpFuel fuel cfg p2 b
      | .EConditional a b c => printExpFuel fuel cfg 4 a ++ " ? " ++ printExpFuel fuel cfg 4 b ++
          " : " ++ printExpFuel fuel cfg 4 c
      | .ECast t a => "(" ++ printType cfg t ++ ") " ++ printExpFuel fuel cfg p a
      | .ECompound t i => "(" ++ printType cfg t ++ ") " ++ printInitFuel fuel cfg i
      | .ECall f args => printCallFuel fuel cfg f args p
    if p < prec then "(" ++ body ++ ")" else body

  def printCallFuel : Nat → Config → exp → List exp → Nat → String
    | 0, _, _, _, _ => ""
    | fuel + 1, cfg, f, args, p =>
        match f.edesc, args with
        | .EVar i, [a1, e2] =>
            match e2.edesc with
            | .EUnop .Oaddrof a2 =>
                if i.name = "__builtin_va_start" then
                  "__builtin_va_start(" ++ printExpFuel fuel cfg 2 a1 ++ ", " ++
                    printExpFuel fuel cfg 2 a2 ++ ")"
                else printOrdinaryCallFuel fuel cfg f args p
            | .ESizeof t =>
                if i.name = "__builtin_va_arg" then
                  "__builtin_va_arg(" ++ printExpFuel fuel cfg 2 a1 ++ ", " ++
                    printType cfg t ++ ")"
                else printOrdinaryCallFuel fuel cfg f args p
            | _ => printOrdinaryCallFuel fuel cfg f args p
        | _, _ => printOrdinaryCallFuel fuel cfg f args p

  def printOrdinaryCallFuel : Nat → Config → exp → List exp → Nat → String
    | 0, _, _, _, _ => ""
    | fuel + 1, cfg, f, args, _p =>
      printExpFuel fuel cfg 16 f ++ "(" ++
        joinSep ", " (args.map (printExpFuel fuel cfg 2)) ++ ")"

  def printInitFuel : Nat → Config → init → String
    | 0, _, _ => ""
    | fuel + 1, cfg, .Init_single e => printExpFuel fuel cfg 2 e
    -- `cparser/Cprint.ml:355,359` print `"%a,@ "` for *every* element, so the
    -- comma and the break follow the last one too: `{1, 2, 3, }`.
    | fuel + 1, cfg, .Init_array il =>
        "{" ++ String.join (il.map (fun i => printInitFuel fuel cfg i ++ ", ")) ++ "}"
    | fuel + 1, cfg, .Init_struct _ il =>
        "{" ++ String.join (il.map (fun p => printInitFuel fuel cfg p.2 ++ ", ")) ++ "}"
    | fuel + 1, cfg, .Init_union _ f i =>
        "{." ++ f.fld_name ++ " = " ++ printInitFuel fuel cfg i ++ "}"

end

def printExp (cfg : Config) (prec : Nat) (e : exp) : String :=
  printExpFuel (Cutil.exp_budget e) cfg prec e

def printInit (cfg : Config) (i : init) : String :=
  printInitFuel (Cutil.init_budget i) cfg i

/-- Public expression printer at the outermost precedence. -/
def print_expr (cfg : Config) (e : exp) : String := printExp cfg 0 e

/-- Print a declaration without storage or initializer. -/
def simple_decl (cfg : Config) (p : ident × typ) : String :=
  dcl cfg true p.2 (" " ++ printIdent cfg p.1)

private def storageText : storage → String
  | .Storage_default => ""
  | .Storage_extern => "extern "
  | .Storage_static => "static "
  | .Storage_auto => ""
  | .Storage_register => "register "

/-- Print a complete local/global declaration. -/
def full_decl (cfg : Config) (d : decl) : String :=
  storageText d.sto ++ dcl cfg true d.ty (" " ++ printIdent cfg d.id) ++
    match d.init with
    | none => ";"
    | some i => " = " ++ printInit cfg i ++ ";"

private def asmOperand (cfg : Config) (op : asm_operand) : String :=
  let label := match op.1 with
    | none => ""
    | some s => "[" ++ s ++ "] "
  label ++ constWithConfig cfg (.CStr op.2.1) ++ " (" ++ print_expr cfg op.2.2 ++ ")"

private def asmOperands (cfg : Config) : List asm_operand → String
  | [] => ""
  | xs => joinSep ", " (xs.map (asmOperand cfg))

private def asmFlags : List String → String
  | [] => ""
  | xs => joinSep ", " (xs.map (fun s => constWithConfig defaultConfig (.CStr s)))

private def expOfStmt : stmt → Option exp
  | .mk (.Sdo e) _ => some e
  | .mk (.Sseq s1 s2) _ =>
      match expOfStmt s1, expOfStmt s2 with
      | some e1, some e2 => some (.mk (.EBinop .Ocomma e1 e2 (.TVoid [])) (.TVoid []))
      | _, _ => none
  | .mk (.Sif e s1 s2) _ =>
      match expOfStmt s1, expOfStmt s2 with
      | some e1, some e2 => some (.mk (.EConditional e e1 e2) (.TVoid []))
      | _, _ => none
  | _ => none

private def labelText (cfg : Config) : slabel → String
  | .Slabel s => s
  | .Scase e _ => "case " ++ print_expr cfg e
  | .Sdefault => "default"

private def isSkip (s : stmt) : Bool :=
  match s.sdesc with
  | .Sskip => true
  | _ => false

private def logicalNot (e : exp) : exp :=
  .mk (.EUnop .Olognot e) (.TInt .IInt [])

mutual

  private def printStmtAtFuel : Nat → Config → Nat → stmt → String
    | 0, _, _, _ => ""
    | fuel + 1, cfg, column, s =>
    let margin := indentation column
    let locPrefix := locationText cfg s.sloc
    let body := match s.sdesc with
      | .Sskip => "/*skip*/;"
      | .Sdo e => print_expr cfg e ++ ";"
      | .Sseq s1 s2 =>
          ((printStmtAtFuel fuel cfg column s1).drop column).toString ++ "\n" ++
            printStmtAtFuel fuel cfg column s2
      | .Sif e s1 s2 =>
          if isSkip s2 then
            "if (" ++ print_expr cfg e ++ ") {\n" ++
              printStmtBlockAtFuel fuel cfg (column + 2) s1 ++ "\n" ++ margin ++ "}"
          else if isSkip s1 then
            "if (" ++ print_expr cfg (logicalNot e) ++ ") {\n" ++
              printStmtBlockAtFuel fuel cfg (column + 2) s2 ++ "\n" ++ margin ++ "}"
          else
            "if (" ++ print_expr cfg e ++ ") {\n" ++
              printStmtBlockAtFuel fuel cfg (column + 2) s1 ++ "\n" ++ margin ++
              "} else {\n" ++ printStmtBlockAtFuel fuel cfg (column + 2) s2 ++
              "\n" ++ margin ++ "}"
      | .Swhile e s1 => "while (" ++ print_expr cfg e ++ ") {\n" ++
          printStmtBlockAtFuel fuel cfg (column + 2) s1 ++ "\n" ++ margin ++ "}"
      | .Sdowhile s1 e => "do {\n" ++ printStmtBlockAtFuel fuel cfg (column + 2) s1 ++
          "\n" ++ margin ++ "} while(" ++ print_expr cfg e ++ ");"
      | .Sfor e1 e2 e3 s1 => "for (" ++ printOptExpFuel fuel cfg e1 ++ "; " ++
          print_expr cfg e2 ++ "; " ++ printOptExpFuel fuel cfg e3 ++ ") {\n" ++
          printStmtBlockAtFuel fuel cfg (column + 2) s1 ++ "\n" ++ margin ++ "}"
      | .Sbreak => "break;"
      | .Scontinue => "continue;"
      | .Sswitch e s1 => "switch (" ++ print_expr cfg e ++ ") {\n" ++
          printStmtBlockAtFuel fuel cfg (column + 2) s1 ++ "\n" ++ margin ++ "}"
      | .Slabeled l s1 => labelText cfg l ++ ":\n" ++ printStmtAtFuel fuel cfg column s1
      | .Sgoto l => "goto " ++ l ++ ";"
      | .Sreturn none => "return;"
      | .Sreturn (some e) => "return " ++ print_expr cfg e ++ ";"
      | .Sblock _ => "{\n" ++ printStmtBlockAtFuel fuel cfg (column + 2) s ++
          "\n" ++ margin ++ "}"
      | .Sdecl d => full_decl cfg d
      | .Sasm a txt outputs inputs flags =>
          "asm" ++ attrText a ++ "(" ++ constWithConfig cfg (.CStr txt) ++
            (if outputs.isEmpty && inputs.isEmpty && flags.isEmpty then ")"
             else " :" ++ asmOperands cfg outputs ++ " :" ++
               asmOperands cfg inputs ++ (if flags.isEmpty then ")" else
                 " : " ++ asmFlags flags ++ ")")) ++ ";"
    margin ++ locPrefix ++ (if locPrefix.isEmpty then "" else margin) ++ body

  private def printStmtBlockAtFuel : Nat → Config → Nat → stmt → String
    | 0, _, _, _ => ""
    | fuel + 1, cfg, column, s =>
    match s.sdesc with
    | .Sblock [] => ""
    | .Sblock (x :: xs) =>
        xs.foldl (fun acc y => acc ++ "\n" ++ printStmtAtFuel fuel cfg column y)
          (printStmtAtFuel fuel cfg column x)
    | _ => printStmtAtFuel fuel cfg column s

  def printOptExpFuel : Nat → Config → stmt → String
    | 0, _, _ => ""
    | fuel + 1, cfg, s =>
    match s.sdesc with
    | .Sskip => "/*nothing*/"
    | _ => match expOfStmt s with
      | some e => print_expr cfg e
      | none => "({ " ++ printStmtAtFuel fuel cfg 0 s ++ " })"

end

/-- Print a C statement with the source formatter's forced vertical breaks. -/
def printStmtFuel (fuel : Nat) (cfg : Config) (s : stmt) : String :=
  printStmtAtFuel fuel cfg 0 s

def printStmtBlockFuel (fuel : Nat) (cfg : Config) (s : stmt) : String :=
  printStmtBlockAtFuel fuel cfg 0 s

def printStmt (cfg : Config) (s : stmt) : String :=
  printStmtFuel (Cutil.stmt_budget s) cfg s

def printStmtBlock (cfg : Config) (s : stmt) : String :=
  printStmtBlockFuel (Cutil.stmt_budget s) cfg s

def printOptExp (cfg : Config) (s : stmt) : String :=
  printOptExpFuel (Cutil.stmt_budget s) cfg s

/-- Print a function definition. -/
def fundef (cfg : Config) (f : fundef) : String :=
  let header := (if f.fd_inline then "inline " else "") ++ storageText f.fd_storage ++
    simple_decl cfg (f.fd_name, .TFun f.fd_ret (some f.fd_params) f.fd_vararg f.fd_attrib)
  let locals := f.fd_locals.map (fun d => indentation 2 ++ full_decl cfg d)
  let body := printStmtBlockAtFuel (Cutil.stmt_budget f.fd_body) cfg 2 f.fd_body
  let contents := locals ++ if body.isEmpty then [] else [body]
  header ++ "\n{\n" ++ joinSep "\n" contents ++ "\n}"

/-- Print a struct/union field declaration. -/
def field (cfg : Config) (f : field) : String :=
  simple_decl cfg ({name := f.fld_name, stamp := 0}, f.fld_typ) ++
    match f.fld_bitfield with
    | none => ";"
    | some n => " : " ++ toString n ++ ";"

/-- Print one located global declaration. -/
def globdecl (cfg : Config) (g : globdecl) : String :=
  let locPrefix := locationText cfg g.gloc
  locPrefix ++ match g.gdesc with
  | .Gdecl d => full_decl cfg d
  | .Gfundef f => fundef cfg f
  | .Gcompositedecl su i a =>
      (match su with | .Struct => "struct" | .Union => "union") ++ attrText a ++
        " " ++ printIdent cfg i ++ ";"
  | .Gcompositedef su i a fs =>
      let fields := fs.map (fun f => indentation 2 ++ field cfg f)
      (match su with | .Struct => "struct" | .Union => "union") ++ attrText a ++
        " " ++ printIdent cfg i ++ " {\n" ++ joinSep "\n" fields ++
        (if fields.isEmpty then "};" else "\n};")
  | .Gtypedef i t => "typedef " ++ simple_decl cfg (i, t) ++ ";"
  | .Genumdef i a items =>
      -- `cparser/Cprint.ml:556` prints `","` after *every* enumerator,
      -- the last one included.
      let values := items.map (fun item => indentation 2 ++
          printIdent cfg item.1 ++ (match item.2.2 with
          | none => ""
          | some e => " = " ++ print_expr cfg e) ++ ",")
      "enum" ++ attrText a ++ " " ++ printIdent cfg i ++ " {\n" ++
        joinSep "\n" values ++ (if values.isEmpty then "};" else "\n};")
  | .Gpragma s => "#pragma " ++ s

/-- Print a complete C intermediate-language program. -/
def printProgram (cfg : Config) (p : program) : String :=
  joinSep "\n\n" (p.map (globdecl cfg)) ++ if p.isEmpty then "\n" else "\n\n\n"

private def guardLoc : location := ("", -1)
private def guardInt : typ := .TInt .IInt []
private def guardIdent (name : String) : ident := { name, stamp := 0 }
private def guardVar (name : String) : exp := .mk (.EVar (guardIdent name)) guardInt
private def guardConst (value : Int) : exp :=
  .mk (.EConst (.CInt value .IInt "")) guardInt
private def guardBinary (op : binary_operator) (left right : exp) : exp :=
  .mk (.EBinop op left right guardInt) guardInt
private def guardStmt (description : stmt_desc) : stmt := .mk description guardLoc

#guard printType defaultConfig (.TInt .IInt [
    .Attr "annot" [.AIdent "tag", .AString "line\n\"quoted\"\\tail\x01"]]) =
  "int __attribute__((annot(tag, \"line\\n\\\"quoted\\\"\\\\tail\\001\")))"

#guard const (.CWStr [0x20ac] .IInt) = "L\"\" \"\\x20ac\" \"\""

private def guardNestedMinus : exp :=
  .mk (.EUnop .Ominus (.mk (.EUnop .Ominus (guardVar "x")) guardInt)) guardInt

#guard print_expr defaultConfig guardNestedMinus = "- -x"

#guard printStmt { printLineNumbers := true }
    (.mk .Sskip ("dir/\"quoted\"\\file.c", 7)) =
  "# 7 \"dir/\\\"quoted\\\"\\\\file.c\"\n/*skip*/;"

private def guardLayoutStmt : stmt :=
  let x := guardVar "x"
  let less := guardBinary .Olt x (guardVar "y")
  let assign := guardBinary .Oassign x (guardConst 1)
  let increment := exp.mk (.EUnop .Opostincr x) guardInt
  guardStmt (.Sif less (guardStmt .Sskip) (guardStmt (.Sblock [
    guardStmt (.Sdo assign),
    guardStmt (.Swhile less (guardStmt (.Sblock [guardStmt (.Sdo increment)])))
  ])))

#guard printStmt defaultConfig guardLayoutStmt =
  "if (!(x < y)) {\n  x = 1;\n  while (x < y) {\n    x++;\n  }\n}"
#guard printOptExp defaultConfig (guardStmt .Sbreak) = "({ break; })"

private def guardFunction : LCC.C.fundef :=
  { fd_storage := .Storage_default
    fd_inline := false
    fd_name := guardIdent "f"
    fd_attrib := []
    fd_ret := guardInt
    fd_params := []
    fd_vararg := false
    fd_locals := [.mk .Storage_default (guardIdent "x") guardInt none]
    fd_body := guardStmt (.Sblock [
      guardStmt (.Sdo (guardBinary .Oassign (guardVar "x") (guardConst 1))),
      guardStmt (.Sreturn (some (guardVar "x")))
    ]) }

#guard fundef defaultConfig guardFunction =
  "int f(void)\n{\n  int x;\n  x = 1;\n  return x;\n}"

private def guardComposite : LCC.C.globdecl :=
  { gdesc := .Gcompositedef .Struct (guardIdent "S") [] [
      { fld_name := "a", fld_typ := guardInt, fld_bitfield := none, fld_anonymous := false },
      { fld_name := "b", fld_typ := guardInt, fld_bitfield := some 3, fld_anonymous := false }
    ]
    gloc := guardLoc }

#guard globdecl defaultConfig guardComposite =
  "struct S {\n  int a;\n  int b : 3;\n};"
#guard printProgram defaultConfig [guardComposite] =
  "struct S {\n  int a;\n  int b : 3;\n};\n\n\n"
#guard printProgram defaultConfig [] = "\n"

/-! Source-compatible spellings from `Cprint.mli`.  They are kept below the
    implementation so names such as `typ` and `program` do not shadow the
    imported C AST types while defining the printer itself. -/

def ident (cfg : Config) (i : LCC.C.ident) : String := printIdent cfg i
def typ (cfg : Config) (t : LCC.C.typ) : String := printType cfg t
def typ_raw (cfg : Config) (t : LCC.C.typ) : String := printTypeRaw cfg t
def exp (cfg : Config) (prec : Nat) (e : LCC.C.exp) : String := printExp cfg prec e
def init (cfg : Config) (i : LCC.C.init) : String := printInit cfg i
def stmt (cfg : Config) (s : LCC.C.stmt) : String := printStmt cfg s
def program (cfg : Config) (p : LCC.C.program) : String := printProgram cfg p

/-- Pure replacement for CompCert's destination-ref based `print_if`. -/
def print_if (p : LCC.C.program) : String := printProgram defaultConfig p

end LCC.Cparser.Cprint
