/- CompCert arm/Asmgen.v. Translation from ARM Mach to pre-expansion
   assembly. Instructions are prepended to the code continuation k. -/
import LCC.ARM.Immediate

namespace LCC.ARM.Asmgen

open Asm Asm.Instruction Ireg ShiftOp

def ireg_of (r : Mreg) : Res Ireg :=
  match preg_of r with
  | .IR mr => .ok mr
  | _ => .error (msg "Asmgen.ireg_of")

def freg_of (r : Mreg) : Res Freg :=
  match preg_of r with
  | .FR mr => .ok mr
  | _ => .error (msg "Asmgen.freg_of")

def transl_shift (s : Shift) (r : Ireg) : ShiftOp :=
  match s with
  | .Slsl n => .SOlsl r n.s_amount
  | .Slsr n => .SOlsr r n.s_amount
  | .Sasr n => .SOasr r n.s_amount
  | .Sror n => .SOror r n.s_amount

def transl_cond (cfg : Config) (c : Condition) (args : List Mreg) (k : Code) : Res Code :=
  match c, args with
  | .Ccomp _, [a, b] | .Ccompu _, [a, b] => do
    return Pcmp (← ireg_of a) (SOreg (← ireg_of b)) :: k
  | .Ccompshift _ s, [a, b] | .Ccompushift _ s, [a, b] => do
    return Pcmp (← ireg_of a) (transl_shift s (← ireg_of b)) :: k
  | .Ccompimm _ n, [a] | .Ccompuimm _ n, [a] => do
    let r ← ireg_of a
    return if is_immed_arith cfg n then Pcmp r (SOimm n) :: k
      else if is_immed_arith cfg (I32.neg n) then Pcmn r (SOimm (I32.neg n)) :: k
      else loadimm cfg IR14 n (Pcmp r (SOreg IR14) :: k)
  | .Ccompf _, [a, b] | .Cnotcompf _, [a, b] => do
    return Pfcmpd (← freg_of a) (← freg_of b) :: k
  | .Ccompfzero _, [a] | .Cnotcompfzero _, [a] => do return Pfcmpzd (← freg_of a) :: k
  | .Ccompfs _, [a, b] | .Cnotcompfs _, [a, b] => do
    return Pfcmps (← freg_of a) (← freg_of b) :: k
  | .Ccompfszero _, [a] | .Cnotcompfszero _, [a] => do return Pfcmpzs (← freg_of a) :: k
  | _, _ => .error (msg "Asmgen.transl_cond")

def cond_for_signed_cmp : Comparison → Testcond
  | .Ceq => .TCeq | .Cne => .TCne | .Clt => .TClt | .Cle => .TCle
  | .Cgt => .TCgt | .Cge => .TCge

def cond_for_unsigned_cmp : Comparison → Testcond
  | .Ceq => .TCeq | .Cne => .TCne | .Clt => .TClo | .Cle => .TCls
  | .Cgt => .TChi | .Cge => .TChs

def cond_for_float_cmp : Comparison → Testcond
  | .Ceq => .TCeq | .Cne => .TCne | .Clt => .TCmi | .Cle => .TCls
  | .Cgt => .TCgt | .Cge => .TCge

def cond_for_float_not_cmp : Comparison → Testcond
  | .Ceq => .TCne | .Cne => .TCeq | .Clt => .TCpl | .Cle => .TChi
  | .Cgt => .TCle | .Cge => .TClt

def cond_for_cond : Condition → Testcond
  | .Ccomp c | .Ccompshift c _ | .Ccompimm c _ => cond_for_signed_cmp c
  | .Ccompu c | .Ccompushift c _ | .Ccompuimm c _ => cond_for_unsigned_cmp c
  | .Ccompf c | .Ccompfzero c | .Ccompfs c | .Ccompfszero c => cond_for_float_cmp c
  | .Cnotcompf c | .Cnotcompfzero c | .Cnotcompfs c | .Cnotcompfszero c => cond_for_float_not_cmp c

private def transl_div (cfg : Config) (instr : Ireg → Ireg → Ireg → Instruction)
    (res a b : Mreg) (k : Code) : Res Code := do
  let r ← ireg_of res
  let x ← ireg_of a
  let y ← ireg_of b
  if cfg.hardware_idiv || (res == .R0 && a == .R0 && b == .R1)
  then return instr r x y :: k
  else Res.assertionFailed

def transl_op (cfg : Config) (op : Operation) (args : List Mreg) (res : Mreg)
    (k : Code) : Res Code :=
  match op, args with
  | .Omove, [a] =>
    match preg_of res, preg_of a with
    | .IR r, .IR s => .ok (Pmov r (SOreg s) :: k)
    | .FR r, .FR s => .ok (Pfcpyd r s :: k)
    | _, _ => .error (msg "Asmgen.Omove")
  | .Ointconst n, [] => do return loadimm cfg (← ireg_of res) n k
  | .Ofloatconst f, [] => do return Pflid (← freg_of res) f :: k
  | .Osingleconst f, [] => do return Pflis (← freg_of res) f :: k
  | .Oaddrsymbol s ofs, [] => do return Ploadsymbol (← ireg_of res) s ofs :: k
  | .Oaddrstack n, [] => do return addimm cfg (← ireg_of res) IR13 n k
  | .Ocast8signed, [a] | .Ocast16signed, [a] => do
    let r ← ireg_of res
    let x ← ireg_of a
    let width : Int32 := if op = .Ocast8signed then 8 else 16
    let shift := I32.sub 32 width
    return if cfg.thumb2_support then Psbfx r x 0 width :: k
      else Pmov r (SOlsl x shift) :: Pmov r (SOasr r shift) :: k
  | .Oadd, [a1, a2] => do
    return Padd (← ireg_of res) (← ireg_of a1) (SOreg (← ireg_of a2)) :: k
  | .Oaddshift s, [a1, a2] => do
    return Padd (← ireg_of res) (← ireg_of a1) (transl_shift s (← ireg_of a2)) :: k
  | .Oaddimm n, [a1] => do
    return addimm cfg (← ireg_of res) (← ireg_of a1) n k
  | .Osub, [a1, a2] => do
    return Psub (← ireg_of res) (← ireg_of a1) (SOreg (← ireg_of a2)) :: k
  | .Osubshift s, [a1, a2] => do
    return Psub (← ireg_of res) (← ireg_of a1) (transl_shift s (← ireg_of a2)) :: k
  | .Orsubshift s, [a1, a2] => do
    return Prsb (← ireg_of res) (← ireg_of a1) (transl_shift s (← ireg_of a2)) :: k
  | .Orsubimm n, [a1] => do
    return rsubimm cfg (← ireg_of res) (← ireg_of a1) n k
  | .Omul, [a1, a2] => do
    return Pmul (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Omla, [a1, a2, a3] => do
    return Pmla (← ireg_of res) (← ireg_of a1) (← ireg_of a2) (← ireg_of a3) :: k
  | .Omulhs, [a1, a2] => do
    return Psmull IR14 (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Omulhu, [a1, a2] => do
    return Pumull IR14 (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Odiv, [a1, a2] => transl_div cfg Psdiv res a1 a2 k
  | .Odivu, [a1, a2] => transl_div cfg Pudiv res a1 a2 k
  | .Oand, [a1, a2] => do
    return Pand (← ireg_of res) (← ireg_of a1) (SOreg (← ireg_of a2)) :: k
  | .Oandshift s, [a1, a2] => do
    return Pand (← ireg_of res) (← ireg_of a1) (transl_shift s (← ireg_of a2)) :: k
  | .Oandimm n, [a1] => do
    return andimm cfg (← ireg_of res) (← ireg_of a1) n k
  | .Oor, [a1, a2] => do
    return Porr (← ireg_of res) (← ireg_of a1) (SOreg (← ireg_of a2)) :: k
  | .Oorshift s, [a1, a2] => do
    return Porr (← ireg_of res) (← ireg_of a1) (transl_shift s (← ireg_of a2)) :: k
  | .Oorimm n, [a1] => do
    return orimm cfg (← ireg_of res) (← ireg_of a1) n k
  | .Oxor, [a1, a2] => do
    return Peor (← ireg_of res) (← ireg_of a1) (SOreg (← ireg_of a2)) :: k
  | .Oxorshift s, [a1, a2] => do
    return Peor (← ireg_of res) (← ireg_of a1) (transl_shift s (← ireg_of a2)) :: k
  | .Oxorimm n, [a1] => do
    return xorimm cfg (← ireg_of res) (← ireg_of a1) n k
  | .Obic, [a1, a2] => do
    return Pbic (← ireg_of res) (← ireg_of a1) (SOreg (← ireg_of a2)) :: k
  | .Obicshift s, [a1, a2] => do
    return Pbic (← ireg_of res) (← ireg_of a1) (transl_shift s (← ireg_of a2)) :: k
  | .Onot, [a1] => do
    return Pmvn (← ireg_of res) (SOreg (← ireg_of a1)) :: k
  | .Onotshift s, [a1] => do
    return Pmvn (← ireg_of res) (transl_shift s (← ireg_of a1)) :: k
  | .Oshl, [a1, a2] => do
    return Plsl (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshr, [a1, a2] => do
    return Pasr (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshru, [a1, a2] => do
    return Plsr (← ireg_of res) (← ireg_of a1) (← ireg_of a2) :: k
  | .Oshift s, [a1] => do
    return Pmov (← ireg_of res) (transl_shift s (← ireg_of a1)) :: k
  | .Oshrximm n, [a1] => do
    let r ← ireg_of res
    let x ← ireg_of a1
    return if n = 0 then Pmov r (SOreg x) :: k
      else Pmov IR14 (SOasr x 31) :: Padd IR14 x (SOlsr IR14 (I32.sub 32 n)) ::
        Pmov r (SOasr IR14 n) :: k
  | .Onegf, [a1] => do
    return Pfnegd (← freg_of res) (← freg_of a1) :: k
  | .Oabsf, [a1] => do
    return Pfabsd (← freg_of res) (← freg_of a1) :: k
  | .Oaddf, [a1, a2] => do
    return Pfaddd (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Osubf, [a1, a2] => do
    return Pfsubd (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Omulf, [a1, a2] => do
    return Pfmuld (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Odivf, [a1, a2] => do
    return Pfdivd (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Onegfs, [a1] => do
    return Pfnegs (← freg_of res) (← freg_of a1) :: k
  | .Oabsfs, [a1] => do
    return Pfabss (← freg_of res) (← freg_of a1) :: k
  | .Oaddfs, [a1, a2] => do
    return Pfadds (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Osubfs, [a1, a2] => do
    return Pfsubs (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Omulfs, [a1, a2] => do
    return Pfmuls (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Odivfs, [a1, a2] => do
    return Pfdivs (← freg_of res) (← freg_of a1) (← freg_of a2) :: k
  | .Osingleoffloat, [a1] => do
    return Pfcvtsd (← freg_of res) (← freg_of a1) :: k
  | .Ofloatofsingle, [a1] => do
    return Pfcvtds (← freg_of res) (← freg_of a1) :: k
  | .Ointoffloat, [a1] => do
    return Pftosizd (← ireg_of res) (← freg_of a1) :: k
  | .Ointuoffloat, [a1] => do
    return Pftouizd (← ireg_of res) (← freg_of a1) :: k
  | .Ofloatofint, [a1] => do
    return Pfsitod (← freg_of res) (← ireg_of a1) :: k
  | .Ofloatofintu, [a1] => do
    return Pfuitod (← freg_of res) (← ireg_of a1) :: k
  | .Ointofsingle, [a1] => do
    return Pftosizs (← ireg_of res) (← freg_of a1) :: k
  | .Ointuofsingle, [a1] => do
    return Pftouizs (← ireg_of res) (← freg_of a1) :: k
  | .Osingleofint, [a1] => do
    return Pfsitos (← freg_of res) (← ireg_of a1) :: k
  | .Osingleofintu, [a1] => do
    return Pfuitos (← freg_of res) (← ireg_of a1) :: k
  | .Ocmp c, _ => do
    let r ← ireg_of res
    transl_cond cfg c args (Pmovite (cond_for_cond c) r (SOimm 1) (SOimm 0) :: k)
  | .Osel c _, a :: b :: rest =>
    match preg_of res with
    | .IR r => do
      let x ← ireg_of a
      let y ← ireg_of b
      if x = y then return Pmov r (SOreg x) :: k
      else transl_cond cfg c rest (Pmovite (cond_for_cond c) r (SOreg x) (SOreg y) :: k)
    | .FR r => do
      let x ← freg_of a
      let y ← freg_of b
      if x = y then return Pfcpyd r x :: k
      else transl_cond cfg c rest (Pfmovite (cond_for_cond c) r x y :: k)
    | _ => .error (msg "Asmgen.Osel")
  | _, _ => .error (msg "Asmgen.transl_op")

def indexed_memory_access (cfg : Config) (op : Ireg → Int32 → Instruction)
    (imm : Int32 → Int32) (base : Ireg) (n : Int32) (k : Code) : Code :=
  let n1 := imm n
  if n = n1 then op base n :: k
  else addimm cfg IR14 base (I32.sub n n1) (op IR14 n1 :: k)

def loadind_int (cfg : Config) (base : Ireg) (ofs : Ptrofs) (dst : Ireg) (k : Code) :=
  indexed_memory_access cfg (fun b n => Pldr dst b (SOimm n)) (mk_immed_mem_word cfg) base ofs k

def loadind (cfg : Config) (base : Ireg) (ofs : Ptrofs) (ty : Typ) (dst : Mreg)
    (k : Code) : Res Code :=
  let access := fun op imm => indexed_memory_access cfg op imm base ofs k
  match ty, preg_of dst with
  | .Tint, .IR r => .ok (loadind_int cfg base ofs r k)
  | .Tany32, .IR r => .ok (access (fun b n => Pldr_a r b (SOimm n)) (mk_immed_mem_word cfg))
  | .Tsingle, .FR r => .ok (access (Pflds r) mk_immed_mem_float)
  | .Tfloat, .FR r => .ok (access (Pfldd r) mk_immed_mem_float)
  | .Tany64, .FR r => .ok (access (Pfldd_a r) mk_immed_mem_float)
  | _, _ => .error (msg "Asmgen.loadind")

def storeind (cfg : Config) (src : Mreg) (base : Ireg) (ofs : Ptrofs) (ty : Typ)
    (k : Code) : Res Code :=
  let access := fun op imm => indexed_memory_access cfg op imm base ofs k
  match ty, preg_of src with
  | .Tint, .IR r => .ok (access (fun b n => Pstr r b (SOimm n)) (mk_immed_mem_word cfg))
  | .Tany32, .IR r => .ok (access (fun b n => Pstr_a r b (SOimm n)) (mk_immed_mem_word cfg))
  | .Tsingle, .FR r => .ok (access (Pfsts r) mk_immed_mem_float)
  | .Tfloat, .FR r => .ok (access (Pfstd r) mk_immed_mem_float)
  | .Tany64, .FR r => .ok (access (Pfstd_a r) mk_immed_mem_float)
  | _, _ => .error (msg "Asmgen.storeind")

def save_lr (cfg : Config) (n : Ptrofs) (k : Code) : Code :=
  let n1 := mk_immed_mem_word cfg n
  if n = n1 then Pstr IR14 IR13 (SOimm n) :: k
  else addimm cfg IR12 IR13 (I32.sub n n1) (Pstr IR14 IR12 (SOimm n1) :: k)

def save_lr_preserves_R12 (cfg : Config) (n : Ptrofs) := n == mk_immed_mem_word cfg n

def transl_memory_access (cfg : Config) (op : Ireg → Int32 → Instruction)
    (gen : Option (Ireg → ShiftOp → Instruction)) (imm : Int32 → Int32)
    (addr : Addressing) (args : List Mreg) (k : Code) : Res Code :=
  match addr, args with
  | .Aindexed n, [a] => do return indexed_memory_access cfg op imm (← ireg_of a) n k
  | .Aindexed2, [a, b] =>
    match gen with
    | some g => do return g (← ireg_of a) (SOreg (← ireg_of b)) :: k
    | none => .error (msg "Asmgen.Aindexed2")
  | .Aindexed2shift s, [a, b] =>
    match gen with
    | some g => do return g (← ireg_of a) (transl_shift s (← ireg_of b)) :: k
    | none => .error (msg "Asmgen.Aindexed2shift")
  | .Ainstack ofs, [] => .ok (indexed_memory_access cfg op imm IR13 ofs k)
  | _, _ => .error (msg "Asmgen.transl_memory_access")

def transl_memory_access_int (cfg : Config) (op : Ireg → Ireg → ShiftOp → Instruction)
    (imm : Int32 → Int32) (dst : Mreg) (addr : Addressing) (args : List Mreg) (k : Code) :
    Res Code := do
  let rd ← ireg_of dst
  transl_memory_access cfg (fun b n => op rd b (SOimm n)) (some (op rd)) imm addr args k

def transl_memory_access_float (cfg : Config) (op : Freg → Ireg → Int32 → Instruction)
    (dst : Mreg) (addr : Addressing) (args : List Mreg) (k : Code) : Res Code := do
  let rd ← freg_of dst
  transl_memory_access cfg (op rd) none mk_immed_mem_float addr args k

def transl_load (cfg : Config) (chunk : MemoryChunk) (addr : Addressing)
    (args : List Mreg) (dst : Mreg) (k : Code) : Res Code :=
  let word := mk_immed_mem_word cfg
  match chunk with
  | .Mint8signed => transl_memory_access_int cfg Pldrsb mk_immed_mem_small dst addr args k
  | .Mint8unsigned => transl_memory_access_int cfg Pldrb word dst addr args k
  | .Mint16signed => transl_memory_access_int cfg Pldrsh mk_immed_mem_small dst addr args k
  | .Mint16unsigned => transl_memory_access_int cfg Pldrh mk_immed_mem_small dst addr args k
  | .Mint32 => transl_memory_access_int cfg Pldr word dst addr args k
  | .Mfloat32 => transl_memory_access_float cfg Pflds dst addr args k
  | .Mfloat64 => transl_memory_access_float cfg Pfldd dst addr args k
  | _ => .error (msg "Asmgen.transl_load")

def transl_store (cfg : Config) (chunk : MemoryChunk) (addr : Addressing)
    (args : List Mreg) (src : Mreg) (k : Code) : Res Code :=
  match chunk with
  | .Mint8unsigned => transl_memory_access_int cfg Pstrb (mk_immed_mem_word cfg) src addr args k
  | .Mint16unsigned => transl_memory_access_int cfg Pstrh mk_immed_mem_small src addr args k
  | .Mint32 => transl_memory_access_int cfg Pstr (mk_immed_mem_word cfg) src addr args k
  | .Mfloat32 => transl_memory_access_float cfg Pfsts src addr args k
  | .Mfloat64 => transl_memory_access_float cfg Pfstd src addr args k
  | _ => .error (msg "Asmgen.transl_store")

def transl_instr (cfg : Config) (f : Mach.Function) (i : Mach.Instruction)
    (r12_is_parent : Bool) (k : Code) : Res Code :=
  match i with
  | .Mgetstack ofs ty dst => loadind cfg IR13 ofs ty dst k
  | .Msetstack src ofs ty => storeind cfg src IR13 ofs ty k
  | .Mgetparam ofs ty dst => do
    let c ← loadind cfg IR12 ofs ty dst k
    return if r12_is_parent then c else loadind_int cfg IR13 f.fn_link_ofs IR12 c
  | .Mop op args res => transl_op cfg op args res k
  | .Mload chunk addr args dst => transl_load cfg chunk addr args dst k
  | .Mstore chunk addr args src => transl_store cfg chunk addr args src k
  | .Mcall sg (.inl arg) => do return Pblreg (← ireg_of arg) sg :: k
  | .Mcall sg (.inr id) => .ok (Pblsymb id sg :: k)
  | .Mtailcall sg (.inl arg) => do
    let r ← ireg_of arg
    return loadind_int cfg IR13 f.fn_retaddr_ofs IR14
      (Pfreeframe f.fn_stacksize f.fn_link_ofs :: Pbreg r sg :: k)
  | .Mtailcall sg (.inr id) =>
    .ok (loadind_int cfg IR13 f.fn_retaddr_ofs IR14
      (Pfreeframe f.fn_stacksize f.fn_link_ofs :: Pbsymb id sg :: k))
  | .Mbuiltin ef args res =>
    .ok (Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k)
  | .Mlabel l => .ok (Plabel l :: k)
  | .Mgoto l => .ok (Pb l :: k)
  | .Mcond c args l => transl_cond cfg c args (Pbc (cond_for_cond c) l :: k)
  | .Mjumptable arg tbl => do return Pbtbl (← ireg_of arg) tbl :: k
  | .Mreturn =>
    .ok (loadind_int cfg IR13 f.fn_retaddr_ofs IR14
      (Pfreeframe f.fn_stacksize f.fn_link_ofs :: Pbreg IR14 f.fn_sig :: k))

def it1_is_parent (before : Bool) : Mach.Instruction → Bool
  | .Msetstack .. => before
  | .Mgetparam _ _ dst => dst != .R12
  | .Mop .Omove _ dst => before && dst != .R12
  | _ => false

def transl_code (cfg : Config) (f : Mach.Function) : Mach.Code → Bool → Res Code
  | [], _ => .ok []
  | i :: rest, p => do
    let k ← transl_code cfg f rest (it1_is_parent p i)
    transl_instr cfg f i p k

def transl_code_rec (cfg : Config) (f : Mach.Function) :
    Mach.Code → Bool → (Code → Res Code) → Res Code
  | [], _, k => k []
  | i :: rest, p, k =>
    transl_code_rec cfg f rest (it1_is_parent p i) (fun c => transl_instr cfg f i p c >>= k)

def transl_code' (cfg : Config) (f : Mach.Function) (il : Mach.Code) (p : Bool) :=
  transl_code_rec cfg f il p Res.ok

theorem transl_code_rec_correct (cfg : Config) (f : Mach.Function) (il : Mach.Code)
    (p : Bool) (k : Code → Res Code) :
    transl_code_rec cfg f il p k = (transl_code cfg f il p >>= k) := by
  induction il generalizing p k with
  | nil => rfl
  | cons i il ih =>
    simp only [transl_code_rec, ih, transl_code, bind_assoc]

theorem transl_code'_correct (cfg : Config) (f : Mach.Function) (il : Mach.Code) (p : Bool) :
    transl_code' cfg f il p = transl_code cfg f il p := by
  rw [transl_code', transl_code_rec_correct]
  cases transl_code cfg f il p <;> rfl

def transl_function (cfg : Config) (f : Mach.Function) : Res Asm.Function := do
  let body ← transl_code' cfg f f.fn_code (save_lr_preserves_R12 cfg f.fn_retaddr_ofs)
  return ⟨f.fn_sig, Pallocframe f.fn_stacksize f.fn_link_ofs ::
    save_lr cfg f.fn_retaddr_ofs (Pcfi_rel_offset f.fn_retaddr_ofs :: body)⟩

def transf_function (cfg : Config) (f : Mach.Function) : Res Asm.Function := do
  let tf ← transl_function cfg f
  if I32.max_unsigned < (tf.fn_code.length : Int)
  then .error (msg "code size exceeded")
  else return tf

def transf_fundef (cfg : Config) : Mach.Fundef → Res Asm.Fundef :=
  transf_partial_fundef (transf_function cfg)

def transf_globdef (cfg : Config) :
    Ident × Globdef Mach.Fundef Unit → Res (Ident × Globdef Asm.Fundef Unit)
  | (id, .Gfun f) =>
    match transf_fundef cfg f with
    | .ok tf => .ok (id, .Gfun tf)
    | .error m => .error (.MSG "In function " :: .CTX id :: .MSG ": " :: m)
  | (id, .Gvar v) => .ok (id, .Gvar v)

def transf_program (cfg : Config) (p : Mach.Program) : Res Asm.Program := do
  let gl ← Res.mmap (transf_globdef cfg) p.prog_defs
  return ⟨gl, p.prog_public, p.prog_main⟩

theorem transf_program_inv {cfg : Config} {p : Mach.Program} {tp : Asm.Program}
    (h : transf_program cfg p = .ok tp) :
    tp.prog_main = p.prog_main ∧ tp.prog_public = p.prog_public ∧
    ListForall2 (fun a b => transf_globdef cfg a = .ok b) p.prog_defs tp.prog_defs := by
  unfold transf_program at h
  obtain ⟨gl, hgl, he⟩ := Res.bind_inversion h
  cases he
  exact ⟨rfl, rfl, Res.mmap_inversion _ hgl⟩

theorem transf_function_inv {cfg : Config} {f : Mach.Function} {tf : Asm.Function}
    (h : transf_function cfg f = .ok tf) :
    tf.fn_sig = f.fn_sig ∧ (tf.fn_code.length : Int) ≤ I32.max_unsigned ∧
    ∃ body, transl_code cfg f f.fn_code (save_lr_preserves_R12 cfg f.fn_retaddr_ofs) = .ok body ∧
      tf.fn_code = Pallocframe f.fn_stacksize f.fn_link_ofs ::
        save_lr cfg f.fn_retaddr_ofs (Pcfi_rel_offset f.fn_retaddr_ofs :: body) := by
  unfold transf_function at h
  obtain ⟨g, hg, he⟩ := Res.bind_inversion h
  split at he
  · cases he
  · cases he
    unfold transl_function at hg
    obtain ⟨body, hb, he⟩ := Res.bind_inversion hg
    cases he
    rw [transl_code'_correct] at hb
    exact ⟨rfl, by omega, body, hb, rfl⟩

end LCC.ARM.Asmgen
