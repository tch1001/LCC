/-
  LCC — Lean C Compiler
  Port of `backend/PrintCminor.ml` (OCaml, unverified diagnostic glue).

  CompCert's formatter uses break hints to choose a pleasant layout.  This
  port keeps the same concrete syntax and precedence rules, but returns a
  deterministic String so the eventual driver can choose where to emit it.
-/
import LCC.Backend.Cminor
import LCC.Backend.PrintAST
import LCC.Backend.PrintAsmaux

namespace LCC
namespace PrintCminor

open Cminor

private def defaultAtom (id : Ident) : String := "$" ++ toString id.toNat

private def identStart (c : Char) : Bool := Char.isAlpha c || c = '_'

private def identRest (c : Char) : Bool :=
  Char.isAlphanum c || c = '_' || c = '$'

private def validDollarIdent : List Char → Bool
  | c :: rest => c != '0' && Char.isDigit c && rest.all Char.isDigit
  | [] => false

private def validIdent (s : String) : Bool :=
  match s.toList with
  | '$' :: rest => validDollarIdent rest
  | c :: rest => identStart c && rest.all identRest
  | [] => false

private def keywords : List String :=
  ["absf", "abss", "any32", "any64", "builtin", "case", "default",
   "else", "exit", "extern", "float", "float32", "float64",
   "floatofint", "floatofintu", "floatoflong", "floatoflongu", "goto",
   "if", "int", "int16", "int16s", "int16u", "int32", "int64", "int8",
   "int8s", "int8u", "intoffloat", "intoflong", "intofsingle", "intuoffloat",
   "intuofsingle", "long", "longoffloat", "longofint", "longofintu", "loop",
   "match", "readonly", "return", "single", "singleofint", "singleofintu",
   "singleoflong", "singleoflongu", "stack", "switch", "switchl", "tailcall",
   "var", "void", "volatile", "while"]

/-- `PrintCminor.ident_name`, with the same quoting rule as CompCert. -/
def ident_name (atom : Ident → String) (id : Ident) : String :=
  let s := atom id
  if validIdent s && !(keywords.contains s) then s else "'" ++ s ++ "'"

private inductive Associativity where
  | LtoR | RtoL | NA

private def precedence : Expr → Nat × Associativity
  | .Evar _ | .Econst _ => (16, .NA)
  | .Eunop _ _ => (15, .RtoL)
  | .Ebinop op _ _ =>
      match op with
      | .Omul | .Odiv | .Odivu | .Omod | .Omodu | .Omulf | .Odivf
      | .Omulfs | .Odivfs | .Omull | .Odivl | .Odivlu | .Omodl | .Omodlu =>
          (13, .LtoR)
      | .Oadd | .Osub | .Oaddf | .Osubf | .Oaddfs | .Osubfs | .Oaddl | .Osubl =>
          (12, .LtoR)
      | .Oshl | .Oshr | .Oshru | .Oshll | .Oshrl | .Oshrlu => (11, .LtoR)
      | .Ocmp _ | .Ocmpu _ | .Ocmpf _ | .Ocmpfs _ | .Ocmpl _ | .Ocmplu _ =>
          (10, .LtoR)
      | .Oand | .Oandl => (8, .LtoR)
      | .Oxor | .Oxorl => (7, .LtoR)
      | .Oor | .Oorl => (6, .LtoR)
  | .Eload _ _ => (15, .RtoL)

private def name_of_unop : UnaryOperation → String
  | .Ocast8unsigned => "int8u"
  | .Ocast8signed => "int8s"
  | .Ocast16unsigned => "int16u"
  | .Ocast16signed => "int16s"
  | .Onegint => "-"
  | .Onotint => "~"
  | .Onegf => "-f"
  | .Oabsf => "absf"
  | .Onegfs => "-s"
  | .Oabsfs => "abss"
  | .Osingleoffloat => "float32"
  | .Ofloatofsingle => "float64"
  | .Ointoffloat => "intoffloat"
  | .Ointuoffloat => "intuoffloat"
  | .Ofloatofint => "floatofint"
  | .Ofloatofintu => "floatofintu"
  | .Ointofsingle => "intofsingle"
  | .Ointuofsingle => "intuofsingle"
  | .Osingleofint => "singleofint"
  | .Osingleofintu => "singleofintu"
  | .Onegl => "-l"
  | .Onotl => "~l"
  | .Ointoflong => "intoflong"
  | .Olongofint => "longofint"
  | .Olongofintu => "longofintu"
  | .Olongoffloat => "longoffloat"
  | .Olonguoffloat => "longuoffloat"
  | .Ofloatoflong => "floatoflong"
  | .Ofloatoflongu => "floatoflongu"
  | .Olongofsingle => "longofsingle"
  | .Olonguofsingle => "longuofsingle"
  | .Osingleoflong => "singleoflong"
  | .Osingleoflongu => "singleoflongu"

private def comparison_name : Comparison → String
  | .Ceq => "=="
  | .Cne => "!="
  | .Clt => "<"
  | .Cle => "<="
  | .Cgt => ">"
  | .Cge => ">="

private def name_of_binop : BinaryOperation → String
  | .Oadd => "+"
  | .Osub => "-"
  | .Omul => "*"
  | .Odiv => "/"
  | .Odivu => "/u"
  | .Omod => "%"
  | .Omodu => "%u"
  | .Oand => "&"
  | .Oor => "|"
  | .Oxor => "^"
  | .Oshl => "<<"
  | .Oshr => ">>"
  | .Oshru => ">>u"
  | .Oaddf => "+f"
  | .Osubf => "-f"
  | .Omulf => "*f"
  | .Odivf => "/f"
  | .Oaddfs => "+s"
  | .Osubfs => "-s"
  | .Omulfs => "*s"
  | .Odivfs => "/s"
  | .Oaddl => "+l"
  | .Osubl => "-l"
  | .Omull => "*l"
  | .Odivl => "/l"
  | .Odivlu => "/lu"
  | .Omodl => "%l"
  | .Omodlu => "%lu"
  | .Oandl => "&l"
  | .Oorl => "|l"
  | .Oxorl => "^l"
  | .Oshll => "<<l"
  | .Oshrl => ">>l"
  | .Oshrlu => ">>lu"
  | .Ocmp c => comparison_name c
  | .Ocmpu c => comparison_name c ++ "u"
  | .Ocmpf c => comparison_name c ++ "f"
  | .Ocmpfs c => comparison_name c ++ "s"
  | .Ocmpl c => comparison_name c ++ "l"
  | .Ocmplu c => comparison_name c ++ "lu"

private def quote (s : String) : String := "\"" ++ s ++ "\""

private def constant (atom : Ident → String) : Constant → String
  | .Ointconst n => PrintAsmaux.coqint n
  | .Ofloatconst f => PrintAsmaux.float_F15 f
  | .Osingleconst f => PrintAsmaux.single_F15 f ++ "f"
  | .Olongconst n => PrintAsmaux.coqint64 n ++ "LL"
  | .Oaddrsymbol id ofs =>
      let offset := I64.signed ofs
      if offset = 0 then quote (atom id)
      else "(" ++ quote (atom id) ++ " + " ++ toString offset ++ ")"
  | .Oaddrstack ofs => "&" ++ toString (I64.signed ofs)

private def exprFuel : Expr → Nat
  | .Evar _ | .Econst _ => 1
  | .Eunop _ arg | .Eload _ arg => exprFuel arg + 1
  | .Ebinop _ arg₁ arg₂ => max (exprFuel arg₁) (exprFuel arg₂) + 1

/-- Fuelled version of the Cminor expression printer.  The source formatter
    is recursive over expressions, but precedence causes the recursive calls
    to be hidden inside a computed body.  A height bound makes that recursion
    explicit and kernel-checked; `print_expr` supplies the exact tree height. -/
private def render_expr_fuel (fuel : Nat) (atom : Ident → String) (parent : Nat)
    (e : Expr) : String :=
  match fuel with
  | 0 => "<?>"
  | fuel + 1 =>
      let (prec, assoc) := precedence e
      let (leftPrec, rightPrec) :=
        match assoc with
        | .LtoR => (prec, prec + 1)
        | .RtoL => (prec + 1, prec)
        | .NA => (prec, prec)
      let body := match e with
        | .Evar id => ident_name atom id
        | .Econst c => constant atom c
        | .Eunop op arg =>
            name_of_unop op ++ " " ++ render_expr_fuel fuel atom prec arg
        | .Ebinop op arg₁ arg₂ =>
            render_expr_fuel fuel atom leftPrec arg₁ ++ " " ++ name_of_binop op ++
              " " ++ render_expr_fuel fuel atom rightPrec arg₂
        | .Eload chunk addr =>
            PrintAST.name_of_chunk chunk ++ "[" ++
              render_expr_fuel fuel atom 0 addr ++ "]"
      if prec < parent then "(" ++ body ++ ")" else body

/-- Render a Cminor expression with C-like precedence. -/
def print_expr (atom : Ident → String) (e : Expr) : String :=
  render_expr_fuel (exprFuel e) atom 0 e

private def print_exprs (atom : Ident → String) (es : List Expr) : String :=
  String.intercalate ", " (es.map (print_expr atom))

private def print_sig (sg : Signature) : String :=
  String.intercalate " -> " (sg.sig_args.map PrintAST.name_of_xtype ++
    [PrintAST.name_of_xtype sg.sig_res])

private def just_skips : Stmt → Bool
  | .Sskip => true
  | .Sseq s1 s2 => just_skips s1 && just_skips s2
  | _ => false

private def print_case (isLong : Bool) (item : Int × Nat) : String :=
  let (n, depth) := item
  let suffix := if isLong then "LL" else ""
  " case " ++ toString n ++ suffix ++ ": exit " ++ toString depth ++ ";"

/-- Render a Cminor statement. -/
def print_stmt (atom : Ident → String) : Stmt → String
  | .Sskip => "/*skip*/"
  | .Sassign id rhs => s!"{ident_name atom id} = {print_expr atom rhs};"
  | .Sstore chunk addr rhs =>
      s!"{PrintAST.name_of_chunk chunk}[{print_expr atom addr}] = {print_expr atom rhs};"
  -- CompCert's `@,` between the callee and arguments is a zero-width
  -- formatter break, not a literal comma.
  | .Scall none sg fn args =>
      s!"{print_expr atom fn}({print_exprs atom args}) : {print_sig sg};"
  | .Scall (some id) sg fn args =>
      s!"{ident_name atom id} = {print_expr atom fn}({print_exprs atom args}) : {print_sig sg};"
  | .Stailcall sg fn args =>
      s!"tailcall {print_expr atom fn}({print_exprs atom args}) : {print_sig sg};"
  | .Sbuiltin none ef args =>
      s!"builtin {PrintAST.name_of_external atom ef}({print_exprs atom args}) : {print_sig (ef_sig ef)};"
  | .Sbuiltin (some id) ef args =>
      s!"{ident_name atom id} = builtin {PrintAST.name_of_external atom ef}({print_exprs atom args}) : {print_sig (ef_sig ef)};"
  | .Sseq s1 s2 =>
      if just_skips s1 && just_skips s2 then ""
      else if just_skips s1 then print_stmt atom s2
      else if just_skips s2 then print_stmt atom s1
      else print_stmt atom s1 ++ " " ++ print_stmt atom s2
  | .Sifthenelse cond ifso .Sskip =>
      "if (" ++ print_expr atom cond ++ ") { " ++ print_stmt atom ifso ++ " }"
  | .Sifthenelse cond ifso ifnot =>
      "if (" ++ print_expr atom cond ++ ") { " ++ print_stmt atom ifso ++
        " } else { " ++ print_stmt atom ifnot ++ " }"
  | .Sloop body => "loop { " ++ print_stmt atom body ++ " }"
  | .Sblock body => "{{ " ++ print_stmt atom body ++ " }}"
  | .Sexit depth => s!"exit {depth};"
  | .Sswitch isLong arg cases default =>
      let name := if isLong then "switchl" else "switch"
      name ++ " (" ++ print_expr atom arg ++ ") {" ++
        String.join (cases.map (print_case isLong)) ++
        " default: exit " ++ toString default ++ "; }"
  | .Sreturn none => "return;"
  | .Sreturn (some e) => s!"return {print_expr atom e};"
  | .Slabel lbl body => s!"{ident_name atom lbl}: {print_stmt atom body}"
  | .Sgoto lbl => s!"goto {ident_name atom lbl};"

private def print_varlist (atom : Ident → String) (vars : List Ident) : String :=
  String.intercalate ", " (vars.map (ident_name atom))

/-- Render a Cminor function definition. -/
def print_function (atom : Ident → String) (id : Ident) (f : Function) : String :=
  let header := quote (atom id) ++ "(" ++ print_varlist atom f.fn_params ++ ") : " ++
    print_sig f.fn_sig ++ " { "
  let stack := if f.fn_stackspace = 0 then "" else s!"stack {f.fn_stackspace}; "
  let vars := if f.fn_vars.isEmpty then "" else
    "var " ++ print_varlist atom f.fn_vars ++ "; "
  header ++ stack ++ vars ++ print_stmt atom f.fn_body ++ " }"

private def print_extfun (atom : Ident → String) (id : Ident) (ef : ExternalFunction) : String :=
  "extern " ++ quote (atom id) ++ " = " ++ PrintAST.name_of_external atom ef ++
    " : " ++ print_sig (ef_sig ef)

private def print_init_data (atom : Ident → String) : InitData → String
  | .Init_int8 i => "int8 " ++ PrintAsmaux.coqint i
  | .Init_int16 i => "int16 " ++ PrintAsmaux.coqint i
  | .Init_int32 i => PrintAsmaux.coqint i
  | .Init_int64 i => PrintAsmaux.coqint64 i ++ "LL"
  | .Init_float32 f => "float32 " ++ PrintAsmaux.single_F15 f
  | .Init_float64 f => PrintAsmaux.float_F15 f
  | .Init_space n => "[" ++ toString n ++ "]"
  | .Init_addrof id ofs => toString (I64.signed ofs) ++ "(" ++ quote (atom id) ++ ")"

private def print_globvar (atom : Ident → String) (gv : Globvar Unit) : String :=
  let ro := if gv.gvar_readonly then "readonly " else ""
  let vol := if gv.gvar_volatile then "volatile " else ""
  ro ++ vol ++ "{" ++ String.intercalate "," (gv.gvar_init.map (print_init_data atom)) ++ "}"

private def print_globdef (atom : Ident → String)
    (entry : Ident × Globdef Cminor.fundef Unit) : String :=
  let (id, gd) := entry
  match gd with
  | .Gfun (.External ef) => print_extfun atom id ef
  | .Gfun (.Internal f) => print_function atom id f
  | .Gvar gv => "var " ++ quote (atom id) ++ " " ++ print_globvar atom gv

/-! `PrintCminor.print_program` and `print_if` are pure replacements for the
    source printer's formatter and output-channel global. -/
def print_program (atom : Ident → String) (prog : Cminor.program) : String :=
  let main := if atom prog.prog_main = "main" then ""
    else "= " ++ quote (atom prog.prog_main) ++ "\n"
  let defs := String.intercalate "\n" (prog.prog_defs.map (print_globdef atom))
  main ++ defs ++ "\n"

def print_if (destination : Option String) (prog : Cminor.program) :
    Option (String × String) :=
  destination.map (fun file => (file, print_program defaultAtom prog))

private def callSyntaxGuardSig : Signature :=
  ⟨[.Xint], .Xvoid, cc_default⟩

private def callSyntaxGuardFn : Expr := .Evar .xH

private def callSyntaxGuardArgs : List Expr := [.Evar (.xO .xH)]

private def callSyntaxGuardExternal : ExternalFunction :=
  .EF_external "probe" callSyntaxGuardSig

#guard print_stmt defaultAtom
    (.Scall none callSyntaxGuardSig callSyntaxGuardFn callSyntaxGuardArgs) =
  "$1($2) : int -> void;"
#guard print_stmt defaultAtom
    (.Scall (some (.xI .xH)) callSyntaxGuardSig callSyntaxGuardFn callSyntaxGuardArgs) =
  "$3 = $1($2) : int -> void;"
#guard print_stmt defaultAtom
    (.Stailcall callSyntaxGuardSig callSyntaxGuardFn callSyntaxGuardArgs) =
  "tailcall $1($2) : int -> void;"
#guard print_stmt defaultAtom
    (.Sbuiltin none callSyntaxGuardExternal callSyntaxGuardArgs) =
  "builtin extern \"probe\"($2) : int -> void;"
#guard print_stmt defaultAtom
    (.Sbuiltin (some (.xI .xH)) callSyntaxGuardExternal callSyntaxGuardArgs) =
  "$3 = builtin extern \"probe\"($2) : int -> void;"

end PrintCminor
end LCC
