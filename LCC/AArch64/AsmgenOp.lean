/- From aarch64/Asmgen.v, through transl_op. Symbol relocation is explicit. -/
import LCC.AArch64.Immediate

namespace LCC.AArch64.Asmgen
open Asm Asm.Instruction

def ireg_of (r : Mreg) : Res Ireg :=
  match preg_of r with
  | .IR x => .ok x
  | _ => .error (msg "Asmgen.ireg_of")

def freg_of (r : Mreg) : Res Freg :=
  match preg_of r with
  | .FR x => .ok x
  | _ => .error (msg "Asmgen.freg_of")

def addimm_aux (insn : Iregsp → Iregsp → Int → Instruction)
    (rd r1 : Iregsp) (n : Int) (k : Code) : Code :=
  let lo := n % 4096
  let hi := n - lo
  if hi = 0 then insn rd r1 lo :: k
  else if lo = 0 then insn rd r1 hi :: k
  else insn rd r1 hi :: insn rd rd lo :: k

def addimm32 (rd r1 : Ireg) (n : Int32) (k : Code) : Code :=
  let m := I32.neg n
  if n = I32.zero_ext 24 n then addimm_aux (Paddimm .W) rd r1 (I32.unsigned n) k
  else if m = I32.zero_ext 24 m then addimm_aux (Psubimm .W) rd r1 (I32.unsigned m) k
  else if I32.lt n I32.zero then loadimm32 .X16 m (Psub .W rd r1 .X16 .SOnone :: k)
  else loadimm32 .X16 n (Padd .W rd r1 .X16 .SOnone :: k)

def addimm64 (rd r1 : Iregsp) (n : Int64) (k : Code) : Code :=
  let m := I64.neg n
  if n = I64.zero_ext 24 n then addimm_aux (Paddimm .X) rd r1 (I64.unsigned n) k
  else if m = I64.zero_ext 24 m then addimm_aux (Psubimm .X) rd r1 (I64.unsigned m) k
  else if I64.lt n I64.zero then loadimm64 .X16 m (Psubext rd r1 .X16 (.EOuxtx I32.zero) :: k)
  else loadimm64 .X16 n (Paddext rd r1 .X16 (.EOuxtx I32.zero) :: k)

def logicalimm32 (imm : Ireg → Ireg0 → Int → Instruction)
    (reg : Ireg → Ireg0 → Ireg → ShiftOp → Instruction) (rd r1 : Ireg) (n : Int32) (k : Code) :=
  if is_logical_imm32 n then imm rd r1 (I32.unsigned n) :: k
  else loadimm32 .X16 n (reg rd r1 .X16 .SOnone :: k)

def logicalimm64 (imm : Ireg → Ireg0 → Int → Instruction)
    (reg : Ireg → Ireg0 → Ireg → ShiftOp → Instruction) (rd r1 : Ireg) (n : Int64) (k : Code) :=
  if is_logical_imm64 n then imm rd r1 (I64.unsigned n) :: k
  else loadimm64 .X16 n (reg rd r1 .X16 .SOnone :: k)

def transl_extension (ex : Extension) (a : Int32) : ExtendOp :=
  match ex with
  | .Xsgn32 => .EOsxtw a
  | .Xuns32 => .EOuxtw a

def move_extended_base (rd r1 : Ireg) (ex : Extension) (k : Code) :=
  match ex with
  | .Xsgn32 => Pcvtsw2x rd r1 :: k
  | .Xuns32 => Pcvtuw2x rd r1 :: k

def move_extended (rd r1 : Ireg) (ex : Extension) (a : Int32) (k : Code) :=
  if a = I32.zero then move_extended_base rd r1 ex k
  else move_extended_base rd r1 ex (Padd .X rd .XZR rd (.SOlsl a) :: k)

def arith_extended (ext : Iregsp → Iregsp → Ireg → ExtendOp → Instruction)
    (reg : Ireg → Ireg0 → Ireg → ShiftOp → Instruction)
    (rd r1 r2 : Ireg) (ex : Extension) (a : Int32) (k : Code) :=
  if I32.ltu a (I32.repr 5) then ext rd r1 r2 (transl_extension ex a) :: k
  else move_extended_base .X16 r2 ex (reg rd r1 .X16 (.SOlsl a) :: k)

def shrx32 (rd r1 : Ireg) (n : Int32) (k : Code) :=
  if n = I32.zero then Pmov rd r1 :: k else
  Porr .W .X16 .XZR r1 (.SOasr (I32.repr 31)) ::
  Padd .W .X16 r1 .X16 (.SOlsr (I32.sub I32.iwordsize n)) ::
  Porr .W rd .XZR .X16 (.SOasr n) :: k

def shrx64 (rd r1 : Ireg) (n : Int32) (k : Code) :=
  if n = I32.zero then Pmov rd r1 :: k else
  Porr .X .X16 .XZR r1 (.SOasr (I32.repr 63)) ::
  Padd .X .X16 r1 .X16 (.SOlsr (I32.sub I64.iwordsize' n)) ::
  Porr .X rd .XZR .X16 (.SOasr n) :: k

def loadsymbol (reloc : Ident → Bool) (rd : Ireg) (id : Ident) (ofs : Ptrofs) (k : Code) :=
  if reloc id then
    if ofs = POfs.zero then Ploadsymbol rd id :: k
    else Ploadsymbol rd id :: addimm64 rd rd (POfs.to_int64 ofs) k
  else Padrp rd id ofs :: Paddadr rd rd id ofs :: k

def transl_shift (s : Shift) (a : Int32) : ShiftOp :=
  match s with
  | .Slsl => .SOlsl a
  | .Slsr => .SOlsr a
  | .Sasr => .SOasr a
  | .Sror => .SOror a

def transl_cond (c : Condition) (args : List Mreg) (k : Code) : Res Code := do
  match c, args with
  | .Ccomp _, [a,b] | .Ccompu _, [a,b] =>
      return Pcmp .W (← ireg_of a) (← ireg_of b) .SOnone :: k
  | .Ccompshift _ s n, [a,b] | .Ccompushift _ s n, [a,b] =>
      return Pcmp .W (← ireg_of a) (← ireg_of b) (transl_shift s n) :: k
  | .Ccompimm _ n, [a] | .Ccompuimm _ n, [a] =>
      let r ← ireg_of a
      if is_arith_imm32 n then return Pcmpimm .W r (I32.unsigned n) :: k
      if is_arith_imm32 (I32.neg n) then return Pcmnimm .W r (I32.unsigned (I32.neg n)) :: k
      return loadimm32 .X16 n (Pcmp .W r .X16 .SOnone :: k)
  | .Cmaskzero n, [a] | .Cmasknotzero n, [a] =>
      let r ← ireg_of a
      if is_logical_imm32 n then return Ptstimm .W r (I32.unsigned n) :: k
      return loadimm32 .X16 n (Ptst .W r .X16 .SOnone :: k)
  | .Ccompl _, [a,b] | .Ccomplu _, [a,b] =>
      return Pcmp .X (← ireg_of a) (← ireg_of b) .SOnone :: k
  | .Ccomplshift _ s n, [a,b] | .Ccomplushift _ s n, [a,b] =>
      return Pcmp .X (← ireg_of a) (← ireg_of b) (transl_shift s n) :: k
  | .Ccomplimm _ n, [a] | .Ccompluimm _ n, [a] =>
      let r ← ireg_of a
      if is_arith_imm64 n then return Pcmpimm .X r (I64.unsigned n) :: k
      if is_arith_imm64 (I64.neg n) then return Pcmnimm .X r (I64.unsigned (I64.neg n)) :: k
      return loadimm64 .X16 n (Pcmp .X r .X16 .SOnone :: k)
  | .Cmasklzero n, [a] | .Cmasklnotzero n, [a] =>
      let r ← ireg_of a
      if is_logical_imm64 n then return Ptstimm .X r (I64.unsigned n) :: k
      return loadimm64 .X16 n (Ptst .X r .X16 .SOnone :: k)
  | .Ccompf _, [a,b] | .Cnotcompf _, [a,b] => return Pfcmp .D (← freg_of a) (← freg_of b) :: k
  | .Ccompfzero _, [a] | .Cnotcompfzero _, [a] => return Pfcmp0 .D (← freg_of a) :: k
  | .Ccompfs _, [a,b] | .Cnotcompfs _, [a,b] => return Pfcmp .S (← freg_of a) (← freg_of b) :: k
  | .Ccompfszero _, [a] | .Cnotcompfszero _, [a] => return Pfcmp0 .S (← freg_of a) :: k
  | _, _ => .error (msg "Asmgen.transl_cond")

def cond_for_signed_cmp : Comparison → Testcond
  | .Ceq => .TCeq
  | .Cne => .TCne
  | .Clt => .TClt
  | .Cle => .TCle
  | .Cgt => .TCgt
  | .Cge => .TCge

def cond_for_unsigned_cmp : Comparison → Testcond
  | .Ceq => .TCeq
  | .Cne => .TCne
  | .Clt => .TClo
  | .Cle => .TCls
  | .Cgt => .TChi
  | .Cge => .TChs

def cond_for_float_cmp : Comparison → Testcond
  | .Ceq => .TCeq
  | .Cne => .TCne
  | .Clt => .TCmi
  | .Cle => .TCls
  | .Cgt => .TCgt
  | .Cge => .TCge

def cond_for_float_not_cmp : Comparison → Testcond
  | .Ceq => .TCne
  | .Cne => .TCeq
  | .Clt => .TCpl
  | .Cle => .TChi
  | .Cgt => .TCle
  | .Cge => .TClt

def cond_for_cond : Condition → Testcond
  | .Ccomp cmp => cond_for_signed_cmp cmp
  | .Ccompu cmp => cond_for_unsigned_cmp cmp
  | .Ccompshift cmp _ _ => cond_for_signed_cmp cmp
  | .Ccompushift cmp _ _ => cond_for_unsigned_cmp cmp
  | .Ccompimm cmp _ => cond_for_signed_cmp cmp
  | .Ccompuimm cmp _ => cond_for_unsigned_cmp cmp
  | .Cmaskzero _ => .TCeq
  | .Cmasknotzero _ => .TCne
  | .Ccompl cmp => cond_for_signed_cmp cmp
  | .Ccomplu cmp => cond_for_unsigned_cmp cmp
  | .Ccomplshift cmp _ _ => cond_for_signed_cmp cmp
  | .Ccomplushift cmp _ _ => cond_for_unsigned_cmp cmp
  | .Ccomplimm cmp _ => cond_for_signed_cmp cmp
  | .Ccompluimm cmp _ => cond_for_unsigned_cmp cmp
  | .Cmasklzero _ => .TCeq
  | .Cmasklnotzero _ => .TCne
  | .Ccompf cmp => cond_for_float_cmp cmp
  | .Cnotcompf cmp => cond_for_float_not_cmp cmp
  | .Ccompfzero cmp => cond_for_float_cmp cmp
  | .Cnotcompfzero cmp => cond_for_float_not_cmp cmp
  | .Ccompfs cmp => cond_for_float_cmp cmp
  | .Cnotcompfs cmp => cond_for_float_not_cmp cmp
  | .Ccompfszero cmp => cond_for_float_cmp cmp
  | .Cnotcompfszero cmp => cond_for_float_not_cmp cmp

def transl_op (reloc : Ident → Bool) (op : Operation) (args : List Mreg)
    (res : Mreg) (k : Code) : Res Code := do
  match op, args with
  | .Omove, [a] =>
      match preg_of res, preg_of a with
      | .IR rd, .IR ra => return Pmov rd ra :: k
      | .FR rd, .FR ra => return Pfmov rd ra :: k
      | _, _ => .error (msg "Asmgen.Omove")
  | .Ointconst n, [] => return loadimm32 (← ireg_of res) n k
  | .Olongconst n, [] => return loadimm64 (← ireg_of res) n k
  | .Ofloatconst f, [] =>
      let rd ← freg_of res
      return (if f = Float.zero then Pfmovi .D rd .XZR else Pfmovimmd rd f) :: k
  | .Osingleconst f, [] =>
      let rd ← freg_of res
      return (if f = Float32'.zero then Pfmovi .S rd .XZR else Pfmovimms rd f) :: k
  | .Oaddrsymbol id ofs, [] => return loadsymbol reloc (← ireg_of res) id ofs k
  | .Oaddrstack ofs, [] => return addimm64 (← ireg_of res) .XSP (POfs.to_int64 ofs) k
  | .Oshift s a, [a1] =>
      return Porr .W (← ireg_of res) .XZR (← ireg_of a1) (transl_shift s a) :: k
  | .Oadd, [a1, a2] =>
      return Padd .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oaddshift s a, [a1, a2] =>
      return Padd .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oaddimm n, [a1] =>
      return addimm32 (← ireg_of res) (← ireg_of a1) n k
  | .Oneg, [a1] =>
      return Psub .W (← ireg_of res) .XZR (← ireg_of a1) .SOnone :: k
  | .Onegshift s a, [a1] =>
      return Psub .W (← ireg_of res) .XZR (← ireg_of a1) (transl_shift s a) :: k
  | .Osub, [a1, a2] =>
      return Psub .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Osubshift s a, [a1, a2] =>
      return Psub .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Omul, [a1, a2] =>
      return Pmadd .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .XZR :: k
  | .Omuladd, [a1, a2, a3] =>
      let rd ← ireg_of res
      let r1 ← ireg_of a1
      let r2 ← ireg_of a2
      let r3 ← ireg_of a3
      return Pmadd .W rd r2 r3 r1 :: k
  | .Omulsub, [a1, a2, a3] =>
      let rd ← ireg_of res
      let r1 ← ireg_of a1
      let r2 ← ireg_of a2
      let r3 ← ireg_of a3
      return Pmsub .W rd r2 r3 r1 :: k
  | .Odiv, [a1, a2] =>
      return Psdiv .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Odivu, [a1, a2] =>
      return Pudiv .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oand, [a1, a2] =>
      return Pand .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oandshift s a, [a1, a2] =>
      return Pand .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oandimm n, [a1] =>
      return logicalimm32 (Pandimm .W) (Pand .W) (← ireg_of res) (← ireg_of a1) n k
  | .Oor, [a1, a2] =>
      return Porr .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oorshift s a, [a1, a2] =>
      return Porr .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oorimm n, [a1] =>
      return logicalimm32 (Porrimm .W) (Porr .W) (← ireg_of res) (← ireg_of a1) n k
  | .Oxor, [a1, a2] =>
      return Peor .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oxorshift s a, [a1, a2] =>
      return Peor .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oxorimm n, [a1] =>
      return logicalimm32 (Peorimm .W) (Peor .W) (← ireg_of res) (← ireg_of a1) n k
  | .Onot, [a1] =>
      return Porn .W (← ireg_of res) .XZR (← ireg_of a1) .SOnone :: k
  | .Onotshift s a, [a1] =>
      return Porn .W (← ireg_of res) .XZR (← ireg_of a1) (transl_shift s a) :: k
  | .Obic, [a1, a2] =>
      return Pbic .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Obicshift s a, [a1, a2] =>
      return Pbic .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oorn, [a1, a2] =>
      return Porn .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oornshift s a, [a1, a2] =>
      return Porn .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oeqv, [a1, a2] =>
      return Peon .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oeqvshift s a, [a1, a2] =>
      return Peon .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oshl, [a1, a2] =>
      return Plslv .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshr, [a1, a2] =>
      return Pasrv .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshru, [a1, a2] =>
      return Plsrv .W (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshrximm n, [a1] =>
      return shrx32 (← ireg_of res) (← ireg_of a1) n k
  | .Ozext s, [a1] =>
      return Pubfiz .W (← ireg_of res) (← ireg_of a1) I32.zero s :: k
  | .Osext s, [a1] =>
      return Psbfiz .W (← ireg_of res) (← ireg_of a1) I32.zero s :: k
  | .Oshlzext s a, [a1] =>
      return Pubfiz .W (← ireg_of res) (← ireg_of a1) a (min s (32 - I32.unsigned a)) :: k
  | .Oshlsext s a, [a1] =>
      return Psbfiz .W (← ireg_of res) (← ireg_of a1) a (min s (32 - I32.unsigned a)) :: k
  | .Ozextshr a s, [a1] =>
      return Pubfx .W (← ireg_of res) (← ireg_of a1) a (min s (32 - I32.unsigned a)) :: k
  | .Osextshr a s, [a1] =>
      return Psbfx .W (← ireg_of res) (← ireg_of a1) a (min s (32 - I32.unsigned a)) :: k
  | .Oshiftl s a, [a1] =>
      return Porr .X (← ireg_of res) .XZR (← ireg_of a1) (transl_shift s a) :: k
  | .Oextend x a, [a1] =>
      return move_extended (← ireg_of res) (← ireg_of a1) x a k
  | .Olowlong, [a1] =>
      let rd ← ireg_of res
      let r1 ← ireg_of a1
      if rd ≠ r1 then Res.assertionFailed else return Pcvtx2w rd :: k
  | .Oaddl, [a1, a2] =>
      return Padd .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oaddlshift s a, [a1, a2] =>
      return Padd .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oaddlext x a, [a1, a2] =>
      return arith_extended Paddext (Padd .X) (← ireg_of res) (← ireg_of a1) (← ireg_of a2) x a k
  | .Oaddlimm n, [a1] =>
      return addimm64 (← ireg_of res) (← ireg_of a1) n k
  | .Onegl, [a1] =>
      return Psub .X (← ireg_of res) .XZR (← ireg_of a1) .SOnone :: k
  | .Oneglshift s a, [a1] =>
      return Psub .X (← ireg_of res) .XZR (← ireg_of a1) (transl_shift s a) :: k
  | .Osubl, [a1, a2] =>
      return Psub .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Osublshift s a, [a1, a2] =>
      return Psub .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Osublext x a, [a1, a2] =>
      return arith_extended Psubext (Psub .X) (← ireg_of res) (← ireg_of a1) (← ireg_of a2) x a k
  | .Omull, [a1, a2] =>
      return Pmadd .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .XZR :: k
  | .Omulladd, [a1, a2, a3] =>
      let rd ← ireg_of res
      let r1 ← ireg_of a1
      let r2 ← ireg_of a2
      let r3 ← ireg_of a3
      return Pmadd .X rd r2 r3 r1 :: k
  | .Omullsub, [a1, a2, a3] =>
      let rd ← ireg_of res
      let r1 ← ireg_of a1
      let r2 ← ireg_of a2
      let r3 ← ireg_of a3
      return Pmsub .X rd r2 r3 r1 :: k
  | .Omullhs, [a1, a2] =>
      return Psmulh (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Omullhu, [a1, a2] =>
      return Pumulh (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Odivl, [a1, a2] =>
      return Psdiv .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Odivlu, [a1, a2] =>
      return Pudiv .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oandl, [a1, a2] =>
      return Pand .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oandlshift s a, [a1, a2] =>
      return Pand .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oandlimm n, [a1] =>
      return logicalimm64 (Pandimm .X) (Pand .X) (← ireg_of res) (← ireg_of a1) n k
  | .Oorl, [a1, a2] =>
      return Porr .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oorlshift s a, [a1, a2] =>
      return Porr .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oorlimm n, [a1] =>
      return logicalimm64 (Porrimm .X) (Porr .X) (← ireg_of res) (← ireg_of a1) n k
  | .Oxorl, [a1, a2] =>
      return Peor .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oxorlshift s a, [a1, a2] =>
      return Peor .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oxorlimm n, [a1] =>
      return logicalimm64 (Peorimm .X) (Peor .X) (← ireg_of res) (← ireg_of a1) n k
  | .Onotl, [a1] =>
      return Porn .X (← ireg_of res) .XZR (← ireg_of a1) .SOnone :: k
  | .Onotlshift s a, [a1] =>
      return Porn .X (← ireg_of res) .XZR (← ireg_of a1) (transl_shift s a) :: k
  | .Obicl, [a1, a2] =>
      return Pbic .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Obiclshift s a, [a1, a2] =>
      return Pbic .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oornl, [a1, a2] =>
      return Porn .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oornlshift s a, [a1, a2] =>
      return Porn .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oeqvl, [a1, a2] =>
      return Peon .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) .SOnone :: k
  | .Oeqvlshift s a, [a1, a2] =>
      return Peon .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (transl_shift s a) :: k
  | .Oshll, [a1, a2] =>
      return Plslv .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshrl, [a1, a2] =>
      return Pasrv .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshrlu, [a1, a2] =>
      return Plsrv .X (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshrlximm n, [a1] =>
      return shrx64 (← ireg_of res) (← ireg_of a1) n k
  | .Ozextl s, [a1] =>
      return Pubfiz .X (← ireg_of res) (← ireg_of a1) I32.zero s :: k
  | .Osextl s, [a1] =>
      return Psbfiz .X (← ireg_of res) (← ireg_of a1) I32.zero s :: k
  | .Oshllzext s a, [a1] =>
      return Pubfiz .X (← ireg_of res) (← ireg_of a1) a (min s (64 - I32.unsigned a)) :: k
  | .Oshllsext s a, [a1] =>
      return Psbfiz .X (← ireg_of res) (← ireg_of a1) a (min s (64 - I32.unsigned a)) :: k
  | .Ozextshrl a s, [a1] =>
      return Pubfx .X (← ireg_of res) (← ireg_of a1) a (min s (64 - I32.unsigned a)) :: k
  | .Osextshrl a s, [a1] =>
      return Psbfx .X (← ireg_of res) (← ireg_of a1) a (min s (64 - I32.unsigned a)) :: k
  | .Onegf, [a1] =>
      return Pfneg .D (← freg_of res) (← freg_of a1) :: k
  | .Oabsf, [a1] =>
      return Pfabs .D (← freg_of res) (← freg_of a1) :: k
  | .Oaddf, [a1, a2] =>
      return Pfadd .D (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Osubf, [a1, a2] =>
      return Pfsub .D (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Omulf, [a1, a2] =>
      return Pfmul .D (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Odivf, [a1, a2] =>
      return Pfdiv .D (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Onegfs, [a1] =>
      return Pfneg .S (← freg_of res) (← freg_of a1) :: k
  | .Oabsfs, [a1] =>
      return Pfabs .S (← freg_of res) (← freg_of a1) :: k
  | .Oaddfs, [a1, a2] =>
      return Pfadd .S (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Osubfs, [a1, a2] =>
      return Pfsub .S (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Omulfs, [a1, a2] =>
      return Pfmul .S (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Odivfs, [a1, a2] =>
      return Pfdiv .S (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Osingleoffloat, [a1] =>
      return Pfcvtsd (← freg_of res) (← freg_of a1) :: k
  | .Ofloatofsingle, [a1] =>
      return Pfcvtds (← freg_of res) (← freg_of a1) :: k
  | .Ointoffloat, [a1] =>
      return Pfcvtzs .W .D (← ireg_of res) (← freg_of a1) :: k
  | .Ointuoffloat, [a1] =>
      return Pfcvtzu .W .D (← ireg_of res) (← freg_of a1) :: k
  | .Ofloatofint, [a1] =>
      return Pscvtf .D .W (← freg_of res) (← ireg_of a1) :: k
  | .Ofloatofintu, [a1] =>
      return Pucvtf .D .W (← freg_of res) (← ireg_of a1) :: k
  | .Ointofsingle, [a1] =>
      return Pfcvtzs .W .S (← ireg_of res) (← freg_of a1) :: k
  | .Ointuofsingle, [a1] =>
      return Pfcvtzu .W .S (← ireg_of res) (← freg_of a1) :: k
  | .Osingleofint, [a1] =>
      return Pscvtf .S .W (← freg_of res) (← ireg_of a1) :: k
  | .Osingleofintu, [a1] =>
      return Pucvtf .S .W (← freg_of res) (← ireg_of a1) :: k
  | .Olongoffloat, [a1] =>
      return Pfcvtzs .X .D (← ireg_of res) (← freg_of a1) :: k
  | .Olonguoffloat, [a1] =>
      return Pfcvtzu .X .D (← ireg_of res) (← freg_of a1) :: k
  | .Ofloatoflong, [a1] =>
      return Pscvtf .D .X (← freg_of res) (← ireg_of a1) :: k
  | .Ofloatoflongu, [a1] =>
      return Pucvtf .D .X (← freg_of res) (← ireg_of a1) :: k
  | .Olongofsingle, [a1] =>
      return Pfcvtzs .X .S (← ireg_of res) (← freg_of a1) :: k
  | .Olonguofsingle, [a1] =>
      return Pfcvtzu .X .S (← ireg_of res) (← freg_of a1) :: k
  | .Osingleoflong, [a1] =>
      return Pscvtf .S .X (← freg_of res) (← ireg_of a1) :: k
  | .Osingleoflongu, [a1] =>
      return Pucvtf .S .X (← freg_of res) (← ireg_of a1) :: k
  | .Ocmp c, _ =>
      let rd ← ireg_of res
      transl_cond c args (Pcset rd (cond_for_cond c) :: k)
  | .Osel c _, a1 :: a2 :: rest =>
      match preg_of res with
      | .IR r =>
          let r1 ← ireg_of a1
          let r2 ← ireg_of a2
          if r1 = r2 then return Pmov r r1 :: k
          transl_cond c rest (Pcsel r r1 r2 (cond_for_cond c) :: k)
      | .FR r =>
          let r1 ← freg_of a1
          let r2 ← freg_of a2
          if r1 = r2 then return Pfmov r r1 :: k
          transl_cond c rest (Pfsel r r1 r2 (cond_for_cond c) :: k)
      | _ => .error (msg "Asmgen.Osel")
  | _, _ => .error (msg "Asmgen.transl_op")

end LCC.AArch64.Asmgen
