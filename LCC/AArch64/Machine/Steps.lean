/- One instruction of expanded assembly, whatever it is. -/
import LCC.AArch64.Machine.Sequences

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs : Regset} {m : Mem} {s : MState} {ge : Genv} {f : Function}
  {b : Block} {o : Ptrofs} {base : Address} {i : Instruction} {img : Image} {library : Address → Option ExternalFunction}

theorem instruction_step (st : Start A zones rs m s) (here : Here A zones img library ge f b o base i rs s)
    (al : Expanded.usesSP i = true → s.sp.toNat % 16 = 0) :
    ∃ l, Holds s.mem s.pc l ∧ 4 * l.length = Expand.byteSize i ∧
      Moves A zones ge i l rs s (Expanded.exec img.relocation ge f i rs m) := by
  obtain ⟨l, h, size, holds⟩ := here.lower
  refine ⟨l, holds, size, ?_⟩
  have ok := here.world.linked f base
  have hc := here.carryOk
  have lit : Literals zones (img.env f base) s.mem := fun dbl bits a ha =>
    let ⟨value, h⟩ := here.world.literal dbl bits a ha
    ⟨value, fun k hk => (h k hk).2⟩
  cases i with
  | Pb => exact sim_b st here h
  | Pbc => exact sim_bc st here h
  | Pbl => exact sim_bl st here h
  | Pbs => exact sim_bs st here h
  | Pblr => exact sim_blr st here h
  | Pbr => exact sim_br st here h
  | Pret => exact sim_ret st here h
  | Pcbnz => exact sim_cbnz st here h
  | Pcbz => exact sim_cbz st here h
  | Ptbnz => exact sim_tbnz st here h
  | Ptbz => exact sim_tbz st here h
  | Pldrw => exact (sim_ldrw st ok al h).moves here size
  | Pldrw_a => exact (sim_ldrw_a st ok al h).moves here size
  | Pldrx => exact (sim_ldrx st ok al h).moves here size
  | Pldrx_a => exact (sim_ldrx_a st ok al h).moves here size
  | Pldrb => exact (sim_ldrb st ok al h).moves here size
  | Pldrsb => exact (sim_ldrsb st ok al h).moves here size
  | Pldrh => exact (sim_ldrh st ok al h).moves here size
  | Pldrsh => exact (sim_ldrsh st ok al h).moves here size
  | Pldrzw => exact (sim_ldrzw st ok al h).moves here size
  | Pldrsw => exact (sim_ldrsw st ok al h).moves here size
  | Pldp => exact (sim_ldp st ok al h).moves here size
  | Pstrw => exact (sim_strw st ok al h).moves here size
  | Pstrw_a => exact (sim_strw_a st ok al h).moves here size
  | Pstrx => exact (sim_strx st ok al h).moves here size
  | Pstrx_a => exact (sim_strx_a st ok al h).moves here size
  | Pstrb => exact (sim_strb st ok al h).moves here size
  | Pstrh => exact (sim_strh st ok al h).moves here size
  | Pstp => exact (sim_stp st ok al h).moves here size
  | Paddimm => exact (sim_addimm st h).moves here size
  | Psubimm => exact (sim_subimm st h).moves here size
  | Pcmpimm => exact (sim_cmpimm st h).moves here size
  | Pcmnimm => exact (sim_cmnimm st h).moves here size
  | Pmov => exact (sim_mov st h).moves here size
  | Pandimm => exact (sim_andimm st h).moves here size
  | Peorimm => exact (sim_eorimm st h).moves here size
  | Porrimm => exact (sim_orrimm st h).moves here size
  | Ptstimm => exact (sim_tstimm st h).moves here size
  | Pmovz => exact (sim_movz st h).moves here size
  | Pmovn => exact (sim_movn st h).moves here size
  | Pmovk => exact (sim_movk st h).moves here size
  | Padrp => exact (sim_adrp ok st h).moves here size
  | Paddadr => exact (sim_addadr ok st h).moves here size
  | Psbfiz => exact (sim_sbfiz st h).moves here size
  | Psbfx => exact (sim_sbfx st h).moves here size
  | Pubfiz => exact (sim_ubfiz st h).moves here size
  | Pubfx => exact (sim_ubfx st h).moves here size
  | Padd => exact (sim_add st h).moves here size
  | Psub => exact (sim_sub st h).moves here size
  | Pcmp => exact (sim_cmp st h).moves here size
  | Paddext => exact (sim_addext st h).moves here size
  | Psubext => exact (sim_subext st h).moves here size
  | Pcmpext => exact (sim_cmpext st h).moves here size
  | Pand => exact (sim_and st h).moves here size
  | Pbic => exact (sim_bic st h).moves here size
  | Peon => exact (sim_eon st h).moves here size
  | Peor => exact (sim_eor st h).moves here size
  | Porr => exact (sim_orr st h).moves here size
  | Porn => exact (sim_orn st h).moves here size
  | Ptst => exact (sim_tst st h).moves here size
  | Pasrv => exact (sim_asrv st h).moves here size
  | Plslv => exact (sim_lslv st h).moves here size
  | Plsrv => exact (sim_lsrv st h).moves here size
  | Prorv => exact (sim_rorv st h).moves here size
  | Pcls => exact (sim_cls st h).moves here size
  | Pclz => exact (sim_clz st h).moves here size
  | Prev => exact (sim_rev st h).moves here size
  | Prev16 => exact (sim_rev16 st h).moves here size
  | Prbit => exact (sim_rbit st h).moves here size
  | Pcsel => exact (sim_csel st hc h).moves here size
  | Pcset => exact (sim_cset st hc h).moves here size
  | Pmadd => exact (sim_madd st h).moves here size
  | Pmsub => exact (sim_msub st h).moves here size
  | Psmulh => exact (sim_smulh st h).moves here size
  | Pumulh => exact (sim_umulh st h).moves here size
  | Psdiv => exact (sim_sdiv st h).moves here size
  | Pudiv => exact (sim_udiv st h).moves here size
  | Pldrs => exact (sim_ldrs st ok al h).moves here size
  | Pldrd => exact (sim_ldrd st ok al h).moves here size
  | Pldrd_a => exact (sim_ldrd_a st ok al h).moves here size
  | Pstrs => exact (sim_strs st ok al h).moves here size
  | Pstrd => exact (sim_strd st ok al h).moves here size
  | Pstrd_a => exact (sim_strd_a st ok al h).moves here size
  | Pfmov => exact (sim_fmov st h).moves here size
  | Pfmovimms => exact (sim_fmovimms lit st h).moves here size
  | Pfmovimmd => exact (sim_fmovimmd lit st h).moves here size
  | Pfmovi => exact (sim_fmovi st h).moves here size
  | Pfcvtds => exact (sim_fcvtds st h).moves here size
  | Pfcvtsd => exact (sim_fcvtsd st h).moves here size
  | Pfcvtzs => exact (sim_fcvtzs st h).moves here size
  | Pfcvtzu => exact (sim_fcvtzu st h).moves here size
  | Pscvtf => exact (sim_scvtf st h).moves here size
  | Pucvtf => exact (sim_ucvtf st h).moves here size
  | Pfabs => exact (sim_fabs st h).moves here size
  | Pfneg => exact (sim_fneg st h).moves here size
  | Pfsqrt => exact (sim_fsqrt st h).moves here size
  | Pfadd => exact (sim_fadd st h).moves here size
  | Pfdiv => exact (sim_fdiv st h).moves here size
  | Pfmul => exact (sim_fmul st h).moves here size
  | Pfnmul => exact (sim_fnmul st h).moves here size
  | Pfsub => exact (sim_fsub st h).moves here size
  | Pfmadd => exact (sim_fmadd st h).moves here size
  | Pfmsub => exact (sim_fmsub st h).moves here size
  | Pfnmadd => exact (sim_fnmadd st h).moves here size
  | Pfnmsub => exact (sim_fnmsub st h).moves here size
  | Pfmax => exact (sim_fmax st h).moves here size
  | Pfmin => exact (sim_fmin st h).moves here size
  | Pfcmp => exact (sim_fcmp st h).moves here size
  | Pfcmp0 => exact (sim_fcmp0 st h).moves here size
  | Pfsel => exact (sim_fsel st hc h).moves here size
  | Plabel => exact (sim_label st h).moves here size
  | Ploadsymbol => exact (sim_loadsymbol ok st h).moves here size
  | Pcvtsw2x => exact (sim_cvtsw2x st h).moves here size
  | Pcvtuw2x => exact (sim_cvtuw2x st h).moves here size
  | Pcvtx2w => exact (sim_cvtx2w st h).moves here size
  | Pbtbl => exact sim_btbl st here h
  | Pnop => exact (sim_nop st h).moves here size
  | Pcfi_adjust => exact (sim_cfi_adjust st h).moves here size
  | Pcfi_rel_offset => exact (sim_cfi_rel_offset st h).moves here size
  | Pcmn => intro _ _ eq; contradiction
  | Pcmnext => intro _ _ eq; contradiction
  | Pallocframe => intro _ _ eq; contradiction
  | Pfreeframe => intro _ _ eq; contradiction
  | Pbuiltin => intro _ _ eq; contradiction
end LCC.AArch64.Machine
