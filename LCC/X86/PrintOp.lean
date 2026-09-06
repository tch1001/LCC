/-
  LCC — Lean C Compiler
  Port of x86/PrintOp.ml (OCaml, unverified in CompCert too):
  pretty-printing of operators, conditions and addressing modes, used by
  the RTL/LTL/Mach printers (`-dRTL` and friends).

  Source of truth: /home/degen2/lcc/x86/PrintOp.ml

  Design: OCaml's `reg : formatter -> 'a -> unit` printers become
  `reg : A → String`, and every `fprintf pp ...` becomes a `String`
  result.  Number formats follow OCaml's `Printf`:
    `%ld`/`%Ld` signed decimal, `%lu`/`%Lu` unsigned decimal,
    `%lx` lowercase hex, `Z.to_string` plain decimal of a `Z`,
    `%.15F` OCaml float lexeme (`PrintAsmaux.float_F15`).
-/
import LCC.X86.Op
import LCC.Backend.PrintAsmaux

namespace LCC
namespace PrintOp

open PrintAsmaux

/-- `PrintOp.comparison_name`. -/
def comparison_name : Comparison → String
  | .Ceq => "=="
  | .Cne => "!="
  | .Clt => "<"
  | .Cle => "<="
  | .Cgt => ">"
  | .Cge => ">="

/-- `PrintOp.print_condition`. -/
def print_condition {A : Type} (reg : A → String) : Condition × List A → String
  | (.Ccomp c, [r1, r2]) => s!"{reg r1} {comparison_name c}s {reg r2}"
  | (.Ccompu c, [r1, r2]) => s!"{reg r1} {comparison_name c}u {reg r2}"
  | (.Ccompimm c n, [r1]) => s!"{reg r1} {comparison_name c}s {coqint n}"
  | (.Ccompuimm c n, [r1]) => s!"{reg r1} {comparison_name c}u {uint32_dec n}"
  | (.Ccompl c, [r1, r2]) => s!"{reg r1} {comparison_name c}ls {reg r2}"
  | (.Ccomplu c, [r1, r2]) => s!"{reg r1} {comparison_name c}lu {reg r2}"
  | (.Ccomplimm c n, [r1]) => s!"{reg r1} {comparison_name c}ls {coqint64 n}"
  | (.Ccompluimm c n, [r1]) => s!"{reg r1} {comparison_name c}lu {uint64_dec n}"
  | (.Ccompf c, [r1, r2]) => s!"{reg r1} {comparison_name c}f {reg r2}"
  | (.Cnotcompf c, [r1, r2]) => s!"{reg r1} not({comparison_name c}f) {reg r2}"
  | (.Ccompfs c, [r1, r2]) => s!"{reg r1} {comparison_name c}fs {reg r2}"
  | (.Cnotcompfs c, [r1, r2]) => s!"{reg r1} not({comparison_name c}fs) {reg r2}"
  | (.Cmaskzero n, [r1]) => s!"{reg r1} & 0x{hex32 n} == 0"
  | (.Cmasknotzero n, [r1]) => s!"{reg r1} & 0x{hex32 n} != 0"
  | _ => "<bad condition>"

/-- `Z.to_string` of a `ptrofs` (its `intval`, i.e. the unsigned value). -/
private def zPtrofs (ofs : Ptrofs) : String := toString ofs.toNat

/-- `PrintOp.print_addressing`.  `atom` is `Camlcoq.extern_atom`
    (defaults to `"$<n>"`, as for atoms never registered). -/
def print_addressing {A : Type} (reg : A → String)
    (atom : Ident → String := fun id => "$" ++ toString id.toNat) :
    Addressing × List A → String
  | (.Aindexed n, [r1]) => s!"{reg r1} + {n}"
  | (.Aindexed2 n, [r1, r2]) => s!"{reg r1} + {reg r2} + {n}"
  | (.Ascaled sc n, [r1]) => s!"{reg r1} * {sc} + {n}"
  | (.Aindexed2scaled sc n, [r1, r2]) => s!"{reg r1} + {reg r2} * {sc} + {n}"
  | (.Aglobal id ofs, []) => s!"{atom id} + {zPtrofs ofs}"
  | (.Abased id ofs, [r1]) => s!"{atom id} + {zPtrofs ofs} + {reg r1}"
  | (.Abasedscaled sc id ofs, [r1]) =>
    s!"{atom id} + {zPtrofs ofs} + {reg r1} * {I32.signed (I32.repr sc)}"
  | (.Ainstack ofs, []) => s!"stack({zPtrofs ofs})"
  | _ => "<bad addressing>"

/-- `PrintOp.print_operation`.  `atom` is `Camlcoq.extern_atom`
    (defaults to `"$<n>"`, as for atoms never registered). -/
def print_operation {A : Type} (reg : A → String)
    (atom : Ident → String := fun id => "$" ++ toString id.toNat) :
    Operation × List A → String
  | (.Omove, [r1]) => reg r1
  | (.Ointconst n, []) => coqint n
  | (.Olongconst n, []) => s!"{coqint64 n}L"
  | (.Ofloatconst n, []) => float_F15 n
  | (.Osingleconst n, []) => s!"{single_F15 n}f"
  | (.Oindirectsymbol id, []) => s!"&{atom id}"
  | (.Ocast8signed, [r1]) => s!"int8signed({reg r1})"
  | (.Ocast8unsigned, [r1]) => s!"int8unsigned({reg r1})"
  | (.Ocast16signed, [r1]) => s!"int16signed({reg r1})"
  | (.Ocast16unsigned, [r1]) => s!"int16unsigned({reg r1})"
  | (.Oneg, [r1]) => s!"(- {reg r1})"
  | (.Osub, [r1, r2]) => s!"{reg r1} - {reg r2}"
  | (.Omul, [r1, r2]) => s!"{reg r1} * {reg r2}"
  | (.Omulimm n, [r1]) => s!"{reg r1} * {coqint n}"
  | (.Omulhs, [r1, r2]) => s!"mulhs({reg r1},{reg r2})"
  | (.Omulhu, [r1, r2]) => s!"mulhu({reg r1},{reg r2})"
  | (.Odiv, [r1, r2]) => s!"{reg r1} /s {reg r2}"
  | (.Odivu, [r1, r2]) => s!"{reg r1} /u {reg r2}"
  | (.Omod, [r1, r2]) => s!"{reg r1} %s {reg r2}"
  | (.Omodu, [r1, r2]) => s!"{reg r1} %u {reg r2}"
  | (.Oand, [r1, r2]) => s!"{reg r1} & {reg r2}"
  | (.Oandimm n, [r1]) => s!"{reg r1} & {coqint n}"
  | (.Oor, [r1, r2]) => s!"{reg r1} | {reg r2}"
  | (.Oorimm n, [r1]) => s!"{reg r1} | {coqint n}"
  | (.Oxor, [r1, r2]) => s!"{reg r1} ^ {reg r2}"
  | (.Oxorimm n, [r1]) => s!"{reg r1} ^ {coqint n}"
  | (.Onot, [r1]) => s!"not({reg r1})"
  | (.Oshl, [r1, r2]) => s!"{reg r1} << {reg r2}"
  | (.Oshlimm n, [r1]) => s!"{reg r1} << {coqint n}"
  | (.Oshr, [r1, r2]) => s!"{reg r1} >>s {reg r2}"
  | (.Oshrimm n, [r1]) => s!"{reg r1} >>s {coqint n}"
  | (.Oshrximm n, [r1]) => s!"{reg r1} >>x {coqint n}"
  | (.Oshru, [r1, r2]) => s!"{reg r1} >>u {reg r2}"
  | (.Oshruimm n, [r1]) => s!"{reg r1} >>u {coqint n}"
  | (.Ororimm n, [r1]) => s!"{reg r1} ror {coqint n}"
  | (.Oshldimm n, [r1, r2]) => s!"({reg r1}, {reg r2}) << {coqint n}"
  | (.Olea addr, args) => print_addressing reg atom (addr, args) ++ " (int)"
  | (.Omakelong, [r1, r2]) => s!"makelong({reg r1},{reg r2})"
  | (.Olowlong, [r1]) => s!"lowlong({reg r1})"
  | (.Ohighlong, [r1]) => s!"highlong({reg r1})"
  | (.Ocast32signed, [r1]) => s!"long32signed({reg r1})"
  | (.Ocast32unsigned, [r1]) => s!"long32unsigned({reg r1})"
  | (.Onegl, [r1]) => s!"(-l {reg r1})"
  | (.Osubl, [r1, r2]) => s!"{reg r1} -l {reg r2}"
  | (.Omull, [r1, r2]) => s!"{reg r1} *l {reg r2}"
  | (.Omullimm n, [r1]) => s!"{reg r1} *l {coqint64 n}"
  | (.Omullhs, [r1, r2]) => s!"mullhs({reg r1},{reg r2})"
  | (.Omullhu, [r1, r2]) => s!"mullhu({reg r1},{reg r2})"
  | (.Odivl, [r1, r2]) => s!"{reg r1} /ls {reg r2}"
  | (.Odivlu, [r1, r2]) => s!"{reg r1} /lu {reg r2}"
  | (.Omodl, [r1, r2]) => s!"{reg r1} %ls {reg r2}"
  | (.Omodlu, [r1, r2]) => s!"{reg r1} %lu {reg r2}"
  | (.Oandl, [r1, r2]) => s!"{reg r1} &l {reg r2}"
  | (.Oandlimm n, [r1]) => s!"{reg r1} &l {coqint64 n}"
  | (.Oorl, [r1, r2]) => s!"{reg r1} |l {reg r2}"
  | (.Oorlimm n, [r1]) => s!"{reg r1} |l {coqint64 n}"
  | (.Oxorl, [r1, r2]) => s!"{reg r1} ^l {reg r2}"
  | (.Oxorlimm n, [r1]) => s!"{reg r1} ^l {coqint64 n}"
  | (.Onotl, [r1]) => s!"notl({reg r1})"
  | (.Oshll, [r1, r2]) => s!"{reg r1} <<l {reg r2}"
  | (.Oshllimm n, [r1]) => s!"{reg r1} <<l {coqint n}"
  | (.Oshrl, [r1, r2]) => s!"{reg r1} >>ls {reg r2}"
  | (.Oshrlimm n, [r1]) => s!"{reg r1} >>ls {coqint n}"
  | (.Oshrxlimm n, [r1]) => s!"{reg r1} >>lx {coqint n}"
  | (.Oshrlu, [r1, r2]) => s!"{reg r1} >>lu {reg r2}"
  | (.Oshrluimm n, [r1]) => s!"{reg r1} >>lu {coqint n}"
  | (.Ororlimm n, [r1]) => s!"{reg r1} rorl {coqint n}"
  | (.Oleal addr, args) => print_addressing reg atom (addr, args) ++ " (long)"
  | (.Onegf, [r1]) => s!"negf({reg r1})"
  | (.Oabsf, [r1]) => s!"absf({reg r1})"
  | (.Oaddf, [r1, r2]) => s!"{reg r1} +f {reg r2}"
  | (.Osubf, [r1, r2]) => s!"{reg r1} -f {reg r2}"
  | (.Omulf, [r1, r2]) => s!"{reg r1} *f {reg r2}"
  | (.Odivf, [r1, r2]) => s!"{reg r1} /f {reg r2}"
  | (.Omaxf, [r1, r2]) => s!"max({reg r1}, {reg r2})"
  | (.Ominf, [r1, r2]) => s!"min({reg r1}, {reg r2})"
  | (.Onegfs, [r1]) => s!"negfs({reg r1})"
  | (.Oabsfs, [r1]) => s!"absfs({reg r1})"
  | (.Oaddfs, [r1, r2]) => s!"{reg r1} +fs {reg r2}"
  | (.Osubfs, [r1, r2]) => s!"{reg r1} -fs {reg r2}"
  | (.Omulfs, [r1, r2]) => s!"{reg r1} *fs {reg r2}"
  | (.Odivfs, [r1, r2]) => s!"{reg r1} /fs {reg r2}"
  | (.Osingleoffloat, [r1]) => s!"singleoffloat({reg r1})"
  | (.Ofloatofsingle, [r1]) => s!"floatofsingle({reg r1})"
  | (.Ointoffloat, [r1]) => s!"intoffloat({reg r1})"
  | (.Ofloatofint, [r1]) => s!"floatofint({reg r1})"
  | (.Ointofsingle, [r1]) => s!"intofsingle({reg r1})"
  | (.Osingleofint, [r1]) => s!"singleofint({reg r1})"
  | (.Olongoffloat, [r1]) => s!"longoffloat({reg r1})"
  | (.Ofloatoflong, [r1]) => s!"floatoflong({reg r1})"
  | (.Olongofsingle, [r1]) => s!"longofsingle({reg r1})"
  | (.Osingleoflong, [r1]) => s!"singleoflong({reg r1})"
  | (.Ocmp c, args) => print_condition reg (c, args)
  | (.Osel c ty, r1 :: r2 :: args) =>
    s!"{print_condition reg (c, args)} ?{name_of_type ty} {reg r1} : {reg r2}"
  -- Note: `Oaddlimm` has no case in x86/PrintOp.ml either (prints as
  -- `<bad operator>`); kept faithful.
  | _ => "<bad operator>"

end PrintOp
end LCC
