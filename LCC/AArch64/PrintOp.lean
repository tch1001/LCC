/- CompCert aarch64/PrintOp.ml: operators, conditions and addressing modes
   in the dumps of RTL, LTL and Mach (-drtl, -dltl, -dmach), and the names
   of the registers there (backend/Machregsnames.ml). Not verified, as
   upstream. The numbers are written as OCaml's Printf writes them: %ld and
   %Ld signed, %lx and %Lx unsigned in hexadecimal, %F with 12 digits. -/
import LCC.AArch64.Machregs
import LCC.Backend.PrintAsmaux

namespace LCC.AArch64

namespace Machregsaux

/-- `Machregsnames.name_of_register`. Every register has one name in
    `Machregs.register_names`. -/
def name_of_register (r : Mreg) : Option String :=
  (register_names.find? fun entry => entry.2 = r).map Prod.fst

end Machregsaux

namespace PrintOp

open PrintAsmaux

def comparison_name : Comparison → String
  | .Ceq => "=="
  | .Cne => "!="
  | .Clt => "<"
  | .Cle => "<="
  | .Cgt => ">"
  | .Cge => ">="

def shift (s : Shift) (a : Int32) : String :=
  match s with
  | .Slsl => s!"<< {coqint a}"
  | .Slsr => s!">>u {coqint a}"
  | .Sasr => s!">>s {coqint a}"
  | .Sror => s!"ror {coqint a}"

def shiftl (s : Shift) (a : Int32) : String :=
  match s with
  | .Slsl => s!"<<l {coqint a}"
  | .Slsr => s!">>lu {coqint a}"
  | .Sasr => s!">>ls {coqint a}"
  | .Sror => s!"rorl {coqint a}"

def extend_name : Extension → String
  | .Xsgn32 => "sext"
  | .Xuns32 => "zext"

/-- `sprintf "%F"`. -/
def float_F (n : Float) : String :=
  FloatFormat.ocamlFloatLexem n (FloatFormat.formatBinary 12 n)

def single_F (n : Float32') : String :=
  FloatFormat.ocamlFloatLexem n (FloatFormat.formatBinary 12 n)

def print_condition {A : Type} (reg : A → String) : Condition × List A → String
  | (.Ccomp c, [r1, r2]) => s!"{reg r1} {comparison_name c}s {reg r2}"
  | (.Ccompu c, [r1, r2]) => s!"{reg r1} {comparison_name c}u {reg r2}"
  | (.Ccompimm c n, [r1]) => s!"{reg r1} {comparison_name c}s {coqint n}"
  | (.Ccompuimm c n, [r1]) => s!"{reg r1} {comparison_name c}u {coqint n}"
  | (.Ccompshift c s a, [r1, r2]) => s!"{reg r1} {comparison_name c}s {reg r2} {shift s a.1}"
  | (.Ccompushift c s a, [r1, r2]) => s!"{reg r1} {comparison_name c}u {reg r2} {shift s a.1}"
  | (.Cmaskzero n, [r1]) => s!"{reg r1} & 0x{hex32 n} == 0"
  | (.Cmasknotzero n, [r1]) => s!"{reg r1} & 0x{hex32 n} != 0"
  | (.Ccompl c, [r1, r2]) => s!"{reg r1} {comparison_name c}ls {reg r2}"
  | (.Ccomplu c, [r1, r2]) => s!"{reg r1} {comparison_name c}lu {reg r2}"
  | (.Ccomplimm c n, [r1]) => s!"{reg r1} {comparison_name c}ls {coqint64 n}"
  | (.Ccompluimm c n, [r1]) => s!"{reg r1} {comparison_name c}lu {coqint64 n}"
  | (.Ccomplshift c s a, [r1, r2]) => s!"{reg r1} {comparison_name c}ls {reg r2} {shift s a.1}"
  | (.Ccomplushift c s a, [r1, r2]) => s!"{reg r1} {comparison_name c}lu {reg r2} {shift s a.1}"
  | (.Cmasklzero n, [r1]) => s!"{reg r1} &l 0x{hex64 n} == 0"
  | (.Cmasklnotzero n, [r1]) => s!"{reg r1} &l 0x{hex64 n} != 0"
  | (.Ccompf c, [r1, r2]) => s!"{reg r1} {comparison_name c}f {reg r2}"
  | (.Cnotcompf c, [r1, r2]) => s!"{reg r1} not({comparison_name c}f) {reg r2}"
  | (.Ccompfzero c, [r1]) => s!"{reg r1} {comparison_name c}f 0.0"
  | (.Cnotcompfzero c, [r1]) => s!"{reg r1} not({comparison_name c}f) 0.0"
  | (.Ccompfs c, [r1, r2]) => s!"{reg r1} {comparison_name c}fs {reg r2}"
  | (.Cnotcompfs c, [r1, r2]) => s!"{reg r1} not({comparison_name c}fs) {reg r2}"
  | (.Ccompfszero c, [r1]) => s!"{reg r1} {comparison_name c}fs 0.0"
  | (.Cnotcompfszero c, [r1]) => s!"{reg r1} not({comparison_name c}fs) 0.0"
  | _ => "<bad condition>"

/-- `atom` is `Camlcoq.extern_atom`. Upstream writes `+l` for `Osublext`,
    the 32-bit shift names for `Oeqvlshift` and no width for `Oaddlext`;
    so does this. -/
def print_operation {A : Type} (reg : A → String)
    (atom : Ident → String := fun id => "$" ++ toString id.toNat) :
    Operation × List A → String
  | (.Omove, [r1]) => reg r1
  | (.Ointconst n, []) => coqint n
  | (.Olongconst n, []) => s!"{coqint64 n}L"
  | (.Ofloatconst n, []) => float_F n
  | (.Osingleconst n, []) => s!"{single_F n}f"
  | (.Oaddrsymbol id ofs, []) => s!"\"{atom id}\" + {ptrofs ofs}"
  | (.Oaddrstack ofs, []) => s!"stack({ptrofs ofs})"
  -- 32-bit integer arithmetic
  | (.Oshift s a, [r1]) => s!"{reg r1} {shift s a.1}"
  | (.Oadd, [r1, r2]) => s!"{reg r1} + {reg r2}"
  | (.Oaddshift s a, [r1, r2]) => s!"{reg r1} + {reg r2} {shift s a.1}"
  | (.Oaddimm n, [r1]) => s!"{reg r1} + {coqint n}"
  | (.Oneg, [r1]) => s!"- {reg r1}"
  | (.Onegshift s a, [r1]) => s!"- ({reg r1} {shift s a.1})"
  | (.Osub, [r1, r2]) => s!"{reg r1} - {reg r2}"
  | (.Osubshift s a, [r1, r2]) => s!"{reg r1} - {reg r2} {shift s a.1}"
  | (.Omul, [r1, r2]) => s!"{reg r1} * {reg r2}"
  | (.Omuladd, [r1, r2, r3]) => s!"{reg r3} + {reg r1} * {reg r2}"
  | (.Omulsub, [r1, r2, r3]) => s!"{reg r3} - {reg r1} * {reg r2}"
  | (.Odiv, [r1, r2]) => s!"{reg r1} /s {reg r2}"
  | (.Odivu, [r1, r2]) => s!"{reg r1} /u {reg r2}"
  | (.Oand, [r1, r2]) => s!"{reg r1} & {reg r2}"
  | (.Oandshift s a, [r1, r2]) => s!"{reg r1} & {reg r2} {shift s a.1}"
  | (.Oandimm n, [r1]) => s!"{reg r1} & {coqint n}"
  | (.Oor, [r1, r2]) => s!"{reg r1} | {reg r2}"
  | (.Oorshift s a, [r1, r2]) => s!"{reg r1} | {reg r2} {shift s a.1}"
  | (.Oorimm n, [r1]) => s!"{reg r1} | {coqint n}"
  | (.Oxor, [r1, r2]) => s!"{reg r1} ^ {reg r2}"
  | (.Oxorshift s a, [r1, r2]) => s!"{reg r1} ^ {reg r2} {shift s a.1}"
  | (.Oxorimm n, [r1]) => s!"{reg r1} ^ {coqint n}"
  | (.Onot, [r1]) => s!"~ {reg r1}"
  | (.Onotshift s a, [r1]) => s!"~ ({reg r1} {shift s a.1})"
  | (.Obic, [r1, r2]) => s!"{reg r1} & ~ {reg r2}"
  | (.Obicshift s a, [r1, r2]) => s!"{reg r1} & ~ {reg r2} {shift s a.1}"
  | (.Oorn, [r1, r2]) => s!"{reg r1} | ~ {reg r2}"
  | (.Oornshift s a, [r1, r2]) => s!"{reg r1} | ~ {reg r2} {shift s a.1}"
  | (.Oeqv, [r1, r2]) => s!"{reg r1} ^ ~ {reg r2}"
  | (.Oeqvshift s a, [r1, r2]) => s!"{reg r1} ^ ~ {reg r2} {shift s a.1}"
  | (.Oshl, [r1, r2]) => s!"{reg r1} << {reg r2}"
  | (.Oshr, [r1, r2]) => s!"{reg r1} >>s {reg r2}"
  | (.Oshru, [r1, r2]) => s!"{reg r1} >>u {reg r2}"
  | (.Oshrximm n, [r1]) => s!"{reg r1} >>x {coqint n}"
  | (.Ozext s, [r1]) => s!"zext({s}, {reg r1})"
  | (.Osext s, [r1]) => s!"sext({s}, {reg r1})"
  | (.Oshlzext s a, [r1]) => s!"zext({s}, {reg r1}) << {coqint a.1}"
  | (.Oshlsext s a, [r1]) => s!"sext({s}, {reg r1}) << {coqint a.1}"
  | (.Ozextshr a s, [r1]) => s!"zext({s}, {reg r1} >>u {coqint a.1})"
  | (.Osextshr a s, [r1]) => s!"sext({s}, {reg r1} >>s {coqint a.1})"
  -- 64-bit integer arithmetic
  | (.Oshiftl s a, [r1]) => s!"{reg r1} {shiftl s a.1}"
  | (.Oextend x a, [r1]) => s!"{extend_name x}(32, {reg r1}) <<l {coqint a.1}"
  | (.Omakelong, [r1, r2]) => s!"makelong({reg r1},{reg r2})"
  | (.Olowlong, [r1]) => s!"lowlong({reg r1})"
  | (.Ohighlong, [r1]) => s!"highlong({reg r1})"
  | (.Oaddl, [r1, r2]) => s!"{reg r1} +l {reg r2}"
  | (.Oaddlshift s a, [r1, r2]) => s!"{reg r1} +l {reg r2} {shiftl s a.1}"
  | (.Oaddlext x a, [r1, r2]) => s!"{reg r1} +l {extend_name x}({reg r2}) << {coqint a.1}"
  | (.Oaddlimm n, [r1]) => s!"{reg r1} +l {coqint64 n}"
  | (.Onegl, [r1]) => s!"-l {reg r1}"
  | (.Oneglshift s a, [r1]) => s!"-l ({reg r1} {shiftl s a.1})"
  | (.Osubl, [r1, r2]) => s!"{reg r1} -l {reg r2}"
  | (.Osublext x a, [r1, r2]) => s!"{reg r1} +l {extend_name x}({reg r2}) << {coqint a.1}"
  | (.Osublshift s a, [r1, r2]) => s!"{reg r1} -l {reg r2} {shiftl s a.1}"
  | (.Omull, [r1, r2]) => s!"{reg r1} *l {reg r2}"
  | (.Omulladd, [r1, r2, r3]) => s!"{reg r3} +l {reg r1} *l {reg r2}"
  | (.Omullsub, [r1, r2, r3]) => s!"{reg r3} -l {reg r1} *l {reg r2}"
  | (.Omullhs, [r1, r2]) => s!"{reg r1} *hls {reg r2}"
  | (.Omullhu, [r1, r2]) => s!"{reg r1} *hlu {reg r2}"
  | (.Odivl, [r1, r2]) => s!"{reg r1} /ls {reg r2}"
  | (.Odivlu, [r1, r2]) => s!"{reg r1} /lu {reg r2}"
  | (.Oandl, [r1, r2]) => s!"{reg r1} &l {reg r2}"
  | (.Oandlshift s a, [r1, r2]) => s!"{reg r1} &l {reg r2} {shiftl s a.1}"
  | (.Oandlimm n, [r1]) => s!"{reg r1} &l {coqint64 n}"
  | (.Oorl, [r1, r2]) => s!"{reg r1} |l {reg r2}"
  | (.Oorlshift s a, [r1, r2]) => s!"{reg r1} |l {reg r2} {shiftl s a.1}"
  | (.Oorlimm n, [r1]) => s!"{reg r1} |l {coqint64 n}"
  | (.Oxorl, [r1, r2]) => s!"{reg r1} ^l {reg r2}"
  | (.Oxorlshift s a, [r1, r2]) => s!"{reg r1} ^l {reg r2} {shiftl s a.1}"
  | (.Oxorlimm n, [r1]) => s!"{reg r1} ^l {coqint64 n}"
  | (.Onotl, [r1]) => s!"~l {reg r1}"
  | (.Onotlshift s a, [r1]) => s!"~l ({reg r1} {shiftl s a.1})"
  | (.Obicl, [r1, r2]) => s!"{reg r1} &l ~l {reg r2}"
  | (.Obiclshift s a, [r1, r2]) => s!"{reg r1} &l ~l {reg r2} {shiftl s a.1}"
  | (.Oornl, [r1, r2]) => s!"{reg r1} |l ~l {reg r2}"
  | (.Oornlshift s a, [r1, r2]) => s!"{reg r1} |l ~l {reg r2} {shiftl s a.1}"
  | (.Oeqvl, [r1, r2]) => s!"{reg r1} ^l ~l {reg r2}"
  | (.Oeqvlshift s a, [r1, r2]) => s!"{reg r1} ^l ~l {reg r2} {shift s a.1}"
  | (.Oshll, [r1, r2]) => s!"{reg r1} <<l {reg r2}"
  | (.Oshrl, [r1, r2]) => s!"{reg r1} >>ls {reg r2}"
  | (.Oshrlu, [r1, r2]) => s!"{reg r1} >>lu {reg r2}"
  | (.Oshrlximm n, [r1]) => s!"{reg r1} >>lx {coqint n}"
  | (.Ozextl s, [r1]) => s!"zextl({s}, {reg r1})"
  | (.Osextl s, [r1]) => s!"sextl({s}, {reg r1})"
  | (.Oshllzext s a, [r1]) => s!"zextl({s}, {reg r1}) <<l {coqint a.1}"
  | (.Oshllsext s a, [r1]) => s!"sextl({s}, {reg r1}) <<l {coqint a.1}"
  | (.Ozextshrl a s, [r1]) => s!"zextl({s}, {reg r1} >>lu {coqint a.1})"
  | (.Osextshrl a s, [r1]) => s!"sextl({s}, {reg r1} >>ls {coqint a.1})"
  -- 64-bit floating-point arithmetic
  | (.Onegf, [r1]) => s!"negf({reg r1})"
  | (.Oabsf, [r1]) => s!"absf({reg r1})"
  | (.Oaddf, [r1, r2]) => s!"{reg r1} +f {reg r2}"
  | (.Osubf, [r1, r2]) => s!"{reg r1} -f {reg r2}"
  | (.Omulf, [r1, r2]) => s!"{reg r1} *f {reg r2}"
  | (.Odivf, [r1, r2]) => s!"{reg r1} /f {reg r2}"
  -- 32-bit floating-point arithmetic
  | (.Onegfs, [r1]) => s!"negfs({reg r1})"
  | (.Oabsfs, [r1]) => s!"absfs({reg r1})"
  | (.Oaddfs, [r1, r2]) => s!"{reg r1} +fs {reg r2}"
  | (.Osubfs, [r1, r2]) => s!"{reg r1} -fs {reg r2}"
  | (.Omulfs, [r1, r2]) => s!"{reg r1} *fs {reg r2}"
  | (.Odivfs, [r1, r2]) => s!"{reg r1} /fs {reg r2}"
  | (.Osingleoffloat, [r1]) => s!"singleoffloat({reg r1})"
  | (.Ofloatofsingle, [r1]) => s!"floatofsingle({reg r1})"
  -- Conversions between int and float
  | (.Ointoffloat, [r1]) => s!"intoffloat({reg r1})"
  | (.Ointuoffloat, [r1]) => s!"intuoffloat({reg r1})"
  | (.Ofloatofint, [r1]) => s!"floatofint({reg r1})"
  | (.Ofloatofintu, [r1]) => s!"floatofintu({reg r1})"
  | (.Olongoffloat, [r1]) => s!"longoffloat({reg r1})"
  | (.Olonguoffloat, [r1]) => s!"longuoffloat({reg r1})"
  | (.Ofloatoflong, [r1]) => s!"floatoflong({reg r1})"
  | (.Ofloatoflongu, [r1]) => s!"floatoflongu({reg r1})"
  | (.Ointofsingle, [r1]) => s!"intofsingle({reg r1})"
  | (.Ointuofsingle, [r1]) => s!"intuofsingle({reg r1})"
  | (.Osingleofint, [r1]) => s!"singleofint({reg r1})"
  | (.Osingleofintu, [r1]) => s!"singleofintu({reg r1})"
  | (.Olongofsingle, [r1]) => s!"longofsingle({reg r1})"
  | (.Olonguofsingle, [r1]) => s!"longuofsingle({reg r1})"
  | (.Osingleoflong, [r1]) => s!"singleoflong({reg r1})"
  | (.Osingleoflongu, [r1]) => s!"singleoflongu({reg r1})"
  -- Boolean tests
  | (.Ocmp c, args) => print_condition reg (c, args)
  | (.Osel c ty, r1 :: r2 :: args) =>
    s!"{print_condition reg (c, args)} ?{name_of_type ty} {reg r1} : {reg r2}"
  | _ => "<bad operator>"

def print_addressing {A : Type} (reg : A → String)
    (atom : Ident → String := fun id => "$" ++ toString id.toNat) :
    Addressing × List A → String
  | (.Aindexed n, [r1]) => s!"{reg r1} + {coqint64 n}"
  | (.Aindexed2, [r1, r2]) => s!"{reg r1} + {reg r2}"
  | (.Aindexed2shift a, [r1, r2]) => s!"{reg r1} + {reg r2} << {coqint a.1}"
  | (.Aindexed2ext x a, [r1, r2]) => s!"{reg r1} + {extend_name x}({reg r2}) << {coqint a.1}"
  | (.Aglobal id ofs, []) => s!"\"{atom id}\" + {ptrofs ofs}"
  | (.Ainstack ofs, []) => s!"stack({ptrofs ofs})"
  | _ => "<bad addressing>"

end PrintOp
end LCC.AArch64
