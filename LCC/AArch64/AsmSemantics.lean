/-
  AArch64 instruction execution, following aarch64/Asm.v.
  Assembly expansion introduces additional instructions outside this model.
-/
import LCC.AArch64.AsmAux

namespace LCC.AArch64.Asm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private def exec_other (rel : Relocation) (ge : Genv) (f : Function) (i : Instruction)
    (rs : Regset) (m : Mem) : Outcome :=
  match i with
  | .Pb lbl => goto_label f lbl rs m
  | .Pbc c lbl => branch f lbl rs m true (eval_testcond c rs)
  | .Pbl id _ =>
      let rs' := set rs (.IR .X30) (Val.offset_ptr (rs .PC) POfs.one)
      .Next (set rs' .PC (LCC.Genv.symbol_address ge id 0)) m
  | .Pbs id _ => .Next (set rs .PC (LCC.Genv.symbol_address ge id 0)) m
  | .Pblr r _ =>
      let rs' := set rs (.IR .X30) (Val.offset_ptr (rs .PC) POfs.one)
      .Next (set rs' .PC (rs (.IR r))) m
  | .Pbr r _ | .Pret r => .Next (set rs .PC (rs (.IR r))) m
  | .Pcbnz sz r lbl => branch f lbl rs m false (eval_testzero sz (rs (.IR r)) m)
  | .Pcbz sz r lbl => branch f lbl rs m true (eval_testzero sz (rs (.IR r)) m)
  | .Ptbnz sz r n lbl => branch f lbl rs m true (eval_testbit sz (rs (.IR r)) n)
  | .Ptbz sz r n lbl => branch f lbl rs m false (eval_testbit sz (rs (.IR r)) n)
  | .Pldrw rd a => exec_load rel ge .Mint32 (fun v => v) a (.IR rd) rs m
  | .Pldrw_a rd a => exec_load rel ge .Many32 (fun v => v) a (.IR rd) rs m
  | .Pldrx rd a => exec_load rel ge .Mint64 (fun v => v) a (.IR rd) rs m
  | .Pldrx_a rd a => exec_load rel ge .Many64 (fun v => v) a (.IR rd) rs m
  | .Pldrb .W rd a => exec_load rel ge .Mint8unsigned (fun v => v) a (.IR rd) rs m
  | .Pldrb .X rd a => exec_load rel ge .Mint8unsigned Val.longofintu a (.IR rd) rs m
  | .Pldrsb .W rd a => exec_load rel ge .Mint8signed (fun v => v) a (.IR rd) rs m
  | .Pldrsb .X rd a => exec_load rel ge .Mint8signed Val.longofint a (.IR rd) rs m
  | .Pldrh .W rd a => exec_load rel ge .Mint16unsigned (fun v => v) a (.IR rd) rs m
  | .Pldrh .X rd a => exec_load rel ge .Mint16unsigned Val.longofintu a (.IR rd) rs m
  | .Pldrsh .W rd a => exec_load rel ge .Mint16signed (fun v => v) a (.IR rd) rs m
  | .Pldrsh .X rd a => exec_load rel ge .Mint16signed Val.longofint a (.IR rd) rs m
  | .Pldrzw rd a => exec_load rel ge .Mint32 Val.longofintu a (.IR rd) rs m
  | .Pldrsw rd a => exec_load rel ge .Mint32 Val.longofint a (.IR rd) rs m
  | .Pstrw r a => exec_store rel ge .Mint32 a (rs (.IR r)) rs m
  | .Pstrw_a r a => exec_store rel ge .Many32 a (rs (.IR r)) rs m
  | .Pstrx r a => exec_store rel ge .Mint64 a (rs (.IR r)) rs m
  | .Pstrx_a r a => exec_store rel ge .Many64 a (rs (.IR r)) rs m
  | .Pstrb r a => exec_store rel ge .Mint8unsigned a (rs (.IR r)) rs m
  | .Pstrh r a => exec_store rel ge .Mint16unsigned a (rs (.IR r)) rs m
  | .Paddimm .W rd r1 n =>
      .Next (write rs (preg_of_iregsp rd) (Val.add (rs (preg_of_iregsp r1)) (Vint (I32.repr n)))) m
  | .Paddimm .X rd r1 n =>
      .Next (write rs (preg_of_iregsp rd) (Val.addl (rs (preg_of_iregsp r1)) (Vlong (I64.repr n)))) m
  | .Psubimm .W rd r1 n =>
      .Next (write rs (preg_of_iregsp rd) (Val.sub (rs (preg_of_iregsp r1)) (Vint (I32.repr n)))) m
  | .Psubimm .X rd r1 n =>
      .Next (write rs (preg_of_iregsp rd) (Val.subl (rs (preg_of_iregsp r1)) (Vlong (I64.repr n)))) m
  | .Pcmpimm .W r1 n => .Next (nextinstr (compare_int rs (rs (.IR r1)) (Vint (I32.repr n)) m)) m
  | .Pcmpimm .X r1 n => .Next (nextinstr (compare_long rs (rs (.IR r1)) (Vlong (I64.repr n)) m)) m
  | .Pcmnimm .W r1 n =>
      .Next (nextinstr (compare_int rs (rs (.IR r1)) (Vint (I32.neg (I32.repr n))) m)) m
  | .Pcmnimm .X r1 n =>
      .Next (nextinstr (compare_long rs (rs (.IR r1)) (Vlong (I64.neg (I64.repr n))) m)) m
  | .Pmov rd r1 => .Next (write rs (preg_of_iregsp rd) (rs (preg_of_iregsp r1))) m
  | .Pandimm .W rd r1 n => .Next (write rs (.IR rd) (Val.and (ir0w rs r1) (Vint (I32.repr n)))) m
  | .Pandimm .X rd r1 n => .Next (write rs (.IR rd) (Val.andl (ir0x rs r1) (Vlong (I64.repr n)))) m
  | .Peorimm .W rd r1 n => .Next (write rs (.IR rd) (Val.xor (ir0w rs r1) (Vint (I32.repr n)))) m
  | .Peorimm .X rd r1 n => .Next (write rs (.IR rd) (Val.xorl (ir0x rs r1) (Vlong (I64.repr n)))) m
  | .Ptstimm .W r1 n =>
      .Next (nextinstr (compare_int rs (Val.and (rs (.IR r1)) (Vint (I32.repr n))) (Vint I32.zero) m)) m
  | .Ptstimm .X r1 n =>
      .Next (nextinstr (compare_long rs (Val.andl (rs (.IR r1)) (Vlong (I64.repr n))) (Vlong I64.zero) m)) m
  | .Padrp rd id ofs => .Next (write rs (.IR rd) (rel.high ge id ofs)) m
  | .Paddadr rd r1 id ofs => .Next (write rs (.IR rd) (Val.addl (rs (.IR r1)) (rel.low ge id ofs))) m
  | .Psbfiz .W rd r1 r s =>
      .Next (write rs (.IR rd) (Val.shl (Val.sign_ext s.toNat (rs (.IR r1))) (Vint r))) m
  | .Psbfiz .X rd r1 r s =>
      .Next (write rs (.IR rd) (Val.shll (Val.sign_ext_l s.toNat (rs (.IR r1))) (Vint r))) m
  | .Psbfx .W rd r1 r s =>
      .Next (write rs (.IR rd) (Val.sign_ext s.toNat (Val.shr (rs (.IR r1)) (Vint r)))) m
  | .Psbfx .X rd r1 r s =>
      .Next (write rs (.IR rd) (Val.sign_ext_l s.toNat (Val.shrl (rs (.IR r1)) (Vint r)))) m
  | .Pubfiz .W rd r1 r s =>
      .Next (write rs (.IR rd) (Val.shl (Val.zero_ext s.toNat (rs (.IR r1))) (Vint r))) m
  | .Pubfiz .X rd r1 r s =>
      .Next (write rs (.IR rd) (Val.shll (Val.zero_ext_l s.toNat (rs (.IR r1))) (Vint r))) m
  | .Pubfx .W rd r1 r s =>
      .Next (write rs (.IR rd) (Val.zero_ext s.toNat (Val.shru (rs (.IR r1)) (Vint r)))) m
  | .Pubfx .X rd r1 r s =>
      .Next (write rs (.IR rd) (Val.zero_ext_l s.toNat (Val.shrlu (rs (.IR r1)) (Vint r)))) m
  | .Padd .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.add (ir0w rs r1) (eval_shift_op_int (rs (.IR r2)) s))) m
  | .Padd .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.addl (ir0x rs r1) (eval_shift_op_long (rs (.IR r2)) s))) m
  | .Psub .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.sub (ir0w rs r1) (eval_shift_op_int (rs (.IR r2)) s))) m
  | .Psub .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.subl (ir0x rs r1) (eval_shift_op_long (rs (.IR r2)) s))) m
  | .Pcmp .W r1 r2 s =>
      .Next (nextinstr (compare_int rs (ir0w rs r1) (eval_shift_op_int (rs (.IR r2)) s) m)) m
  | .Pcmp .X r1 r2 s =>
      .Next (nextinstr (compare_long rs (ir0x rs r1) (eval_shift_op_long (rs (.IR r2)) s) m)) m
  | .Pcmn .W r1 r2 s =>
      .Next (nextinstr (compare_int rs (ir0w rs r1) (Val.neg (eval_shift_op_int (rs (.IR r2)) s)) m)) m
  | .Pcmn .X r1 r2 s =>
      .Next (nextinstr (compare_long rs (ir0x rs r1) (Val.negl (eval_shift_op_long (rs (.IR r2)) s)) m)) m
  | .Paddext rd r1 r2 x =>
      .Next (write rs (preg_of_iregsp rd) (Val.addl (rs (preg_of_iregsp r1)) (eval_extend (rs (.IR r2)) x))) m
  | .Psubext rd r1 r2 x =>
      .Next (write rs (preg_of_iregsp rd) (Val.subl (rs (preg_of_iregsp r1)) (eval_extend (rs (.IR r2)) x))) m
  | .Pcmpext r1 r2 x =>
      .Next (nextinstr (compare_long rs (rs (.IR r1)) (eval_extend (rs (.IR r2)) x) m)) m
  | .Pcmnext r1 r2 x =>
      .Next (nextinstr (compare_long rs (rs (.IR r1)) (Val.negl (eval_extend (rs (.IR r2)) x)) m)) m
  | .Pand .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.and (ir0w rs r1) (eval_shift_op_int (rs (.IR r2)) s))) m
  | .Pand .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.andl (ir0x rs r1) (eval_shift_op_long (rs (.IR r2)) s))) m
  | .Pbic .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.and (ir0w rs r1) (Val.notint (eval_shift_op_int (rs (.IR r2)) s)))) m
  | .Pbic .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.andl (ir0x rs r1) (Val.notl (eval_shift_op_long (rs (.IR r2)) s)))) m
  | .Peon .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.xor (ir0w rs r1) (Val.notint (eval_shift_op_int (rs (.IR r2)) s)))) m
  | .Peon .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.xorl (ir0x rs r1) (Val.notl (eval_shift_op_long (rs (.IR r2)) s)))) m
  | .Peor .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.xor (ir0w rs r1) (eval_shift_op_int (rs (.IR r2)) s))) m
  | .Peor .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.xorl (ir0x rs r1) (eval_shift_op_long (rs (.IR r2)) s))) m
  | .Porr .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.or (ir0w rs r1) (eval_shift_op_int (rs (.IR r2)) s))) m
  | .Porr .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.orl (ir0x rs r1) (eval_shift_op_long (rs (.IR r2)) s))) m
  | .Porn .W rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.or (ir0w rs r1) (Val.notint (eval_shift_op_int (rs (.IR r2)) s)))) m
  | .Porn .X rd r1 r2 s =>
      .Next (write rs (.IR rd) (Val.orl (ir0x rs r1) (Val.notl (eval_shift_op_long (rs (.IR r2)) s)))) m
  | .Ptst .W r1 r2 s =>
      .Next (nextinstr (compare_int rs (Val.and (ir0w rs r1) (eval_shift_op_int (rs (.IR r2)) s)) (Vint I32.zero) m)) m
  | .Ptst .X r1 r2 s =>
      .Next (nextinstr (compare_long rs (Val.andl (ir0x rs r1) (eval_shift_op_long (rs (.IR r2)) s)) (Vlong I64.zero) m)) m
  | .Pasrv .W rd r1 r2 => .Next (write rs (.IR rd) (Val.shr (rs (.IR r1)) (rs (.IR r2)))) m
  | .Pasrv .X rd r1 r2 => .Next (write rs (.IR rd) (Val.shrl (rs (.IR r1)) (rs (.IR r2)))) m
  | .Plslv .W rd r1 r2 => .Next (write rs (.IR rd) (Val.shl (rs (.IR r1)) (rs (.IR r2)))) m
  | .Plslv .X rd r1 r2 => .Next (write rs (.IR rd) (Val.shll (rs (.IR r1)) (rs (.IR r2)))) m
  | .Plsrv .W rd r1 r2 => .Next (write rs (.IR rd) (Val.shru (rs (.IR r1)) (rs (.IR r2)))) m
  | .Plsrv .X rd r1 r2 => .Next (write rs (.IR rd) (Val.shrlu (rs (.IR r1)) (rs (.IR r2)))) m
  | .Prorv .W rd r1 r2 => .Next (write rs (.IR rd) (Val.ror (rs (.IR r1)) (rs (.IR r2)))) m
  | .Prorv .X rd r1 r2 => .Next (write rs (.IR rd) (Val.rorl (rs (.IR r1)) (rs (.IR r2)))) m
  | .Pcsel rd r1 r2 cond => .Next (write rs (.IR rd) (select cond rs (rs (.IR r1)) (rs (.IR r2)))) m
  | .Pcset rd cond => .Next (write rs (.IR rd) (Val.of_optbool (eval_testcond cond rs))) m
  | .Pmadd .W rd r1 r2 r3 =>
      .Next (write rs (.IR rd) (Val.add (ir0w rs r3) (Val.mul (rs (.IR r1)) (rs (.IR r2))))) m
  | .Pmadd .X rd r1 r2 r3 =>
      .Next (write rs (.IR rd) (Val.addl (ir0x rs r3) (Val.mull (rs (.IR r1)) (rs (.IR r2))))) m
  | .Pmsub .W rd r1 r2 r3 =>
      .Next (write rs (.IR rd) (Val.sub (ir0w rs r3) (Val.mul (rs (.IR r1)) (rs (.IR r2))))) m
  | .Pmsub .X rd r1 r2 r3 =>
      .Next (write rs (.IR rd) (Val.subl (ir0x rs r3) (Val.mull (rs (.IR r1)) (rs (.IR r2))))) m
  | .Psmulh rd r1 r2 => .Next (write rs (.IR rd) (Val.mullhs (rs (.IR r1)) (rs (.IR r2)))) m
  | .Pumulh rd r1 r2 => .Next (write rs (.IR rd) (Val.mullhu (rs (.IR r1)) (rs (.IR r2)))) m
  | .Psdiv .W rd r1 r2 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.divs (rs (.IR r1)) (rs (.IR r2))))) m
  | .Psdiv .X rd r1 r2 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.divls (rs (.IR r1)) (rs (.IR r2))))) m
  | .Pudiv .W rd r1 r2 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.divu (rs (.IR r1)) (rs (.IR r2))))) m
  | .Pudiv .X rd r1 r2 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.divlu (rs (.IR r1)) (rs (.IR r2))))) m
  | .Pldrs rd a => exec_load rel ge .Mfloat32 (fun v => v) a (.FR rd) rs m
  | .Pldrd rd a => exec_load rel ge .Mfloat64 (fun v => v) a (.FR rd) rs m
  | .Pldrd_a rd a => exec_load rel ge .Many64 (fun v => v) a (.FR rd) rs m
  | .Pstrs r a => exec_store rel ge .Mfloat32 a (rs (.FR r)) rs m
  | .Pstrd r a => exec_store rel ge .Mfloat64 a (rs (.FR r)) rs m
  | .Pstrd_a r a => exec_store rel ge .Many64 a (rs (.FR r)) rs m
  | .Pfmov rd r1 => .Next (write rs (.FR rd) (rs (.FR r1))) m
  | .Pfmovimms rd f => .Next (write (set rs (.IR .X16) .Vundef) (.FR rd) (.Vsingle f)) m
  | .Pfmovimmd rd f => .Next (write (set rs (.IR .X16) .Vundef) (.FR rd) (.Vfloat f)) m
  | .Pfmovi .S rd r1 => .Next (write rs (.FR rd) (float32_of_bits (ir0w rs r1))) m
  | .Pfmovi .D rd r1 => .Next (write rs (.FR rd) (float64_of_bits (ir0x rs r1))) m
  | .Pfcvtds rd r1 => .Next (write rs (.FR rd) (floatofsingle (rs (.FR r1)))) m
  | .Pfcvtsd rd r1 => .Next (write rs (.FR rd) (singleoffloat (rs (.FR r1)))) m
  | .Pfcvtzs .W .S rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.intofsingle (rs (.FR r1))))) m
  | .Pfcvtzs .W .D rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.intoffloat (rs (.FR r1))))) m
  | .Pfcvtzs .X .S rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.longofsingle (rs (.FR r1))))) m
  | .Pfcvtzs .X .D rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.longoffloat (rs (.FR r1))))) m
  | .Pfcvtzu .W .S rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.intuofsingle (rs (.FR r1))))) m
  | .Pfcvtzu .W .D rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.intuoffloat (rs (.FR r1))))) m
  | .Pfcvtzu .X .S rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.longuofsingle (rs (.FR r1))))) m
  | .Pfcvtzu .X .D rd r1 =>
      .Next (write rs (.IR rd) (Val.maketotal (Val.longuoffloat (rs (.FR r1))))) m
  | .Pscvtf .S .W rd r1 =>
      .Next (write rs (.FR rd) (Val.maketotal (Val.singleofint (rs (.IR r1))))) m
  | .Pscvtf .D .W rd r1 => .Next (write rs (.FR rd) (Val.maketotal (Val.floatofint (rs (.IR r1))))) m
  | .Pscvtf .S .X rd r1 =>
      .Next (write rs (.FR rd) (Val.maketotal (Val.singleoflong (rs (.IR r1))))) m
  | .Pscvtf .D .X rd r1 =>
      .Next (write rs (.FR rd) (Val.maketotal (Val.floatoflong (rs (.IR r1))))) m
  | .Pucvtf .S .W rd r1 =>
      .Next (write rs (.FR rd) (Val.maketotal (Val.singleofintu (rs (.IR r1))))) m
  | .Pucvtf .D .W rd r1 =>
      .Next (write rs (.FR rd) (Val.maketotal (Val.floatofintu (rs (.IR r1))))) m
  | .Pucvtf .S .X rd r1 =>
      .Next (write rs (.FR rd) (Val.maketotal (Val.singleoflongu (rs (.IR r1))))) m
  | .Pucvtf .D .X rd r1 =>
      .Next (write rs (.FR rd) (Val.maketotal (Val.floatoflongu (rs (.IR r1))))) m
  | .Pfabs .S rd r1 => .Next (write rs (.FR rd) (Val.absfs (rs (.FR r1)))) m
  | .Pfabs .D rd r1 => .Next (write rs (.FR rd) (Val.absf (rs (.FR r1)))) m
  | .Pfneg .S rd r1 => .Next (write rs (.FR rd) (Val.negfs (rs (.FR r1)))) m
  | .Pfneg .D rd r1 => .Next (write rs (.FR rd) (Val.negf (rs (.FR r1)))) m
  | .Pfadd .S rd r1 r2 =>
      .Next (write rs (.FR rd) (FP32.lift FP32.add (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfadd .D rd r1 r2 =>
      .Next (write rs (.FR rd) (FP64.lift FP64.add (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfdiv .S rd r1 r2 =>
      .Next (write rs (.FR rd) (FP32.lift FP32.div (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfdiv .D rd r1 r2 =>
      .Next (write rs (.FR rd) (FP64.lift FP64.div (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfmul .S rd r1 r2 =>
      .Next (write rs (.FR rd) (FP32.lift FP32.mul (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfmul .D rd r1 r2 =>
      .Next (write rs (.FR rd) (FP64.lift FP64.mul (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfnmul .S rd r1 r2 =>
      .Next (write rs (.FR rd) (Val.negfs (FP32.lift FP32.mul (rs (.FR r1)) (rs (.FR r2))))) m
  | .Pfnmul .D rd r1 r2 =>
      .Next (write rs (.FR rd) (Val.negf (FP64.lift FP64.mul (rs (.FR r1)) (rs (.FR r2))))) m
  | .Pfsub .S rd r1 r2 =>
      .Next (write rs (.FR rd) (FP32.lift FP32.sub (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfsub .D rd r1 r2 =>
      .Next (write rs (.FR rd) (FP64.lift FP64.sub (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfcmp .S r1 r2 => .Next (nextinstr (compare_single rs (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfcmp .D r1 r2 => .Next (nextinstr (compare_float rs (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pfcmp0 .S r1 => .Next (nextinstr (compare_single rs (rs (.FR r1)) (Vsingle Float32'.zero))) m
  | .Pfcmp0 .D r1 => .Next (nextinstr (compare_float rs (rs (.FR r1)) (Vfloat Float.zero))) m
  | .Pfsel rd r1 r2 cond => .Next (write rs (.FR rd) (select cond rs (rs (.FR r1)) (rs (.FR r2)))) m
  | .Pallocframe sz link ra => allocframe rs m sz link ra
  | .Pfreeframe sz link => freeframe rs m sz link
  | .Plabel _ | .Pcfi_rel_offset _ => .Next (nextinstr rs) m
  | .Ploadsymbol rd id => .Next (write rs (.IR rd) (LCC.Genv.symbol_address ge id 0)) m
  | .Pcvtsw2x rd r1 => .Next (write rs (.IR rd) (Val.longofint (rs (.IR r1)))) m
  | .Pcvtuw2x rd r1 => .Next (write rs (.IR rd) (Val.longofintu (rs (.IR r1)))) m
  | .Pcvtx2w rd => .Next (write rs (.IR rd) (Val.loword (rs (.IR rd)))) m
  | .Pbtbl r tbl =>
      let rs' := set rs (.IR .X16) .Vundef
      match rs' (.IR r) with
      | .Vint n =>
          match list_nth_z tbl (I32.unsigned n) with
          | none => .Stuck
          | some lbl => goto_label f lbl rs' m
      | _ => .Stuck
  -- Handled by exec_move before this function is called.
  | .Pmovn .. | .Pmovk .. | .Pmovz .. | .Porrimm .. => .Stuck
  -- Pbuiltin uses the separate external-call step rule.
  | .Pbuiltin .. => .Stuck
  -- Instructions only introduced during assembly expansion.
  | .Pldp .. | .Pstp .. | .Pcls .. | .Pclz .. | .Prev .. | .Prev16 .. | .Prbit ..
  | .Pfsqrt .. | .Pfmadd .. | .Pfmsub .. | .Pfnmadd .. | .Pfnmsub ..
  | .Pfmax .. | .Pfmin .. | .Pnop | .Pcfi_adjust .. => .Stuck

def exec_instr (rel : Relocation) (ge : Genv) (f : Function) (i : Instruction)
    (rs : Regset) (m : Mem) : Outcome :=
  match exec_move i rs with
  | some rs' => .Next rs' m
  | none => exec_other rel ge f i rs m

theorem exec_instr_move (rel : Relocation) (ge : Genv) (f : Function) (m : Mem)
    {i : Instruction} {rs rs' : Regset} (h : exec_move i rs = some rs') :
    exec_instr rel ge f i rs m = .Next rs' m := by
  simp only [exec_instr, h]

theorem exec_instr_builtin (rel : Relocation) (ge : Genv) (f : Function) (rs : Regset) (m : Mem)
    (ef : ExternalFunction) (args : List (BuiltinArg Preg)) (res : BuiltinRes Preg) :
    exec_instr rel ge f (.Pbuiltin ef args res) rs m = .Stuck := by rfl

end LCC.AArch64.Asm
