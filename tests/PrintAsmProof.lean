import LCC.X86.ATTCode
import LCC.X86.PrinterLabels

namespace LCC.PrintAsmProof.Tests

open ATT Asm

#guard address [] "-8(%rsp,%r12,4)" ==
  some (.Addrmode (some .RSP) (some (.R12, 4)) (.inl (-8)))
#guard address [("array", .xH)] "(array + -8)(%rip)" ==
  some (.Addrmode none none (.inr (.xH, I64.repr (-8))))
#guard address [("array", .xH)] "array(%rip)" ==
  some (.Addrmode none none (.inr (.xH, 0)))
#guard address [] "0(%rsi,%rsp,4)" == none
#guard address [] "0(%rsi,%rax,3)" == none
#guard address [] "0(%esi)" == none
#guard address [] "0(%esi)" .long == some (.Addrmode (some .RSI) none (.inl 0))
#guard imm32 "$08" == none
#guard imm32 "$2147483648" == none
#guard imm32 "$-2147483648" == some 0x80000000
#guard wordPair "0x1020304, 0x5060708" == some 0x0506070801020304

private def sampleAddr : Addrmode := .Addrmode (some .RSP) (some (.R9, 4)) (.inl (-24))
private def sampleAddr32 : Addrmode := .Addrmode (some .RDX) none (.inl 12)

/-- One of each supported constructor, plus alternate spellings. -/
private def samples : List Instruction :=
  [ .Pmov_rr .R10 .RCX,
    .Pmovl_ri .R10 7,
    .Pmovq_ri .R10 42,
    .Pmov_rs .R10 .xH,
    .Pmovl_rm .R10 sampleAddr,
    .Pmovq_rm .R10 sampleAddr,
    .Pmovl_mr sampleAddr .RCX,
    .Pmovq_mr sampleAddr .RCX,
    .Pmovsd_ff .XMM12 .XMM1,
    .Pmovsd_fi .XMM12 (Float.of_bits 0x3ff0000000000000),
    .Pmovsd_fm .XMM12 sampleAddr,
    .Pmovsd_mf sampleAddr .XMM1,
    .Pmovss_fi .XMM12 (Float32'.of_bits 0x3f800000),
    .Pmovss_fm .XMM12 sampleAddr,
    .Pmovss_mf sampleAddr .XMM1,
    .Pfldl_m sampleAddr,
    .Pfstpl_m sampleAddr,
    .Pflds_m sampleAddr,
    .Pfstps_m sampleAddr,
    .Pmovb_mr sampleAddr .RCX,
    .Pmovw_mr sampleAddr .RCX,
    .Pmovzb_rr .R10 .RCX,
    .Pmovzb_rm .R10 sampleAddr,
    .Pmovsb_rr .R10 .RCX,
    .Pmovsb_rm .R10 sampleAddr,
    .Pmovzw_rr .R10 .RCX,
    .Pmovzw_rm .R10 sampleAddr,
    .Pmovsw_rr .R10 .RCX,
    .Pmovsw_rm .R10 sampleAddr,
    .Pmovzl_rr .R10 .RCX,
    .Pmovsl_rr .R10 .RCX,
    .Pcvtsd2ss_ff .XMM12 .XMM1,
    .Pcvtss2sd_ff .XMM12 .XMM1,
    .Pcvttsd2si_rf .R10 .XMM1,
    .Pcvtsi2sd_fr .XMM12 .RCX,
    .Pcvttss2si_rf .R10 .XMM1,
    .Pcvtsi2ss_fr .XMM12 .RCX,
    .Pcvttsd2sl_rf .R10 .XMM1,
    .Pcvtsl2sd_fr .XMM12 .RCX,
    .Pcvttss2sl_rf .R10 .XMM1,
    .Pcvtsl2ss_fr .XMM12 .RCX,
    .Pleal .R10 sampleAddr32,
    .Pleaq .R10 sampleAddr,
    .Pnegl .R10,
    .Pnegq .R10,
    .Paddl_ri .R10 7,
    .Paddq_ri .R10 42,
    .Psubl_rr .R10 .RCX,
    .Psubq_rr .R10 .RCX,
    .Pimull_rr .R10 .RCX,
    .Pimulq_rr .R10 .RCX,
    .Pimull_ri .R10 7,
    .Pimulq_ri .R10 42,
    .Pimull_r .R10,
    .Pimulq_r .R10,
    .Pmull_r .R10,
    .Pmulq_r .R10,
    .Pcltd,
    .Pcqto,
    .Pdivl .R10,
    .Pdivq .R10,
    .Pidivl .R10,
    .Pidivq .R10,
    .Pandl_rr .R10 .RCX,
    .Pandq_rr .R10 .RCX,
    .Pandl_ri .R10 7,
    .Pandq_ri .R10 42,
    .Porl_rr .R10 .RCX,
    .Porq_rr .R10 .RCX,
    .Porl_ri .R10 7,
    .Porq_ri .R10 42,
    .Pxorl_r .R10,
    .Pxorq_r .R10,
    .Pxorl_rr .R10 .RCX,
    .Pxorq_rr .R10 .RCX,
    .Pxorl_ri .R10 7,
    .Pxorq_ri .R10 42,
    .Pnotl .R10,
    .Pnotq .R10,
    .Psall_rcl .R10,
    .Psalq_rcl .R10,
    .Psall_ri .R10 7,
    .Psalq_ri .R10 7,
    .Pshrl_rcl .R10,
    .Pshrq_rcl .R10,
    .Pshrl_ri .R10 7,
    .Pshrq_ri .R10 7,
    .Psarl_rcl .R10,
    .Psarq_rcl .R10,
    .Psarl_ri .R10 7,
    .Psarq_ri .R10 7,
    .Pshld_ri .R10 .RCX 7,
    .Prorl_ri .R10 7,
    .Prorq_ri .R10 7,
    .Pcmpl_rr .R10 .RCX,
    .Pcmpq_rr .R10 .RCX,
    .Pcmpl_ri .R10 7,
    .Pcmpq_ri .R10 42,
    .Ptestl_rr .R10 .RCX,
    .Ptestq_rr .R10 .RCX,
    .Ptestl_ri .R10 7,
    .Pcmov .Cond_ge .RCX .RCX,
    .Psetcc .Cond_ge .RCX,
    .Paddd_ff .XMM12 .XMM1,
    .Psubd_ff .XMM12 .XMM1,
    .Pmuld_ff .XMM12 .XMM1,
    .Pdivd_ff .XMM12 .XMM1,
    .Pnegd .XMM12,
    .Pabsd .XMM12,
    .Pcomisd_ff .XMM12 .XMM1,
    .Pxorpd_f .XMM12,
    .Padds_ff .XMM12 .XMM1,
    .Psubs_ff .XMM12 .XMM1,
    .Pmuls_ff .XMM12 .XMM1,
    .Pdivs_ff .XMM12 .XMM1,
    .Pnegs .XMM12,
    .Pabss .XMM12,
    .Pcomiss_ff .XMM12 .XMM1,
    .Pxorps_f .XMM12,
    .Pjmp_l .xH,
    .Pjmp_s .xH signature_main,
    .Pjmp_r .R10 signature_main,
    .Pjcc .Cond_ge .xH,
    .Pjcc2 .Cond_ge .Cond_p .xH,
    .Pjmptbl .R10 [.xH, .xH],
    .Pcall_s .xH signature_main,
    .Pcall_r .R10 signature_main,
    .Pret,
    .Pmov_rm_a .R10 sampleAddr,
    .Pmov_mr_a sampleAddr .RCX,
    .Pmovsd_fm_a .XMM12 sampleAddr,
    .Pmovsd_mf_a sampleAddr .XMM1,
    .Plabel .xH,
    .Padcl_ri .R10 7,
    .Padcl_rr .R10 .RCX,
    .Paddl_mi sampleAddr 7,
    .Paddl_rr .R10 .RCX,
    .Pbsfl .R10 .RCX,
    .Pbsfq .R10 .RCX,
    .Pbsrl .R10 .RCX,
    .Pbsrq .R10 .RCX,
    .Pbswap64 .R10,
    .Pbswap32 .R10,
    .Pbswap16 .R10,
    .Pcfi_adjust 7,
    .Pfmadd132 .XMM12 .XMM1 .XMM4,
    .Pfmadd213 .XMM12 .XMM1 .XMM4,
    .Pfmadd231 .XMM12 .XMM1 .XMM4,
    .Pfmsub132 .XMM12 .XMM1 .XMM4,
    .Pfmsub213 .XMM12 .XMM1 .XMM4,
    .Pfmsub231 .XMM12 .XMM1 .XMM4,
    .Pfnmadd132 .XMM12 .XMM1 .XMM4,
    .Pfnmadd213 .XMM12 .XMM1 .XMM4,
    .Pfnmadd231 .XMM12 .XMM1 .XMM4,
    .Pfnmsub132 .XMM12 .XMM1 .XMM4,
    .Pfnmsub213 .XMM12 .XMM1 .XMM4,
    .Pfnmsub231 .XMM12 .XMM1 .XMM4,
    .Pmaxsd .XMM12 .XMM1,
    .Pminsd .XMM12 .XMM1,
    .Pmovb_rm .R10 sampleAddr,
    .Pmovq_rf .R10 .XMM1,
    .Pmovsq_mr sampleAddr .XMM1,
    .Pmovsq_rm .XMM12 sampleAddr,
    .Pmovsb,
    .Pmovsw,
    .Pmovw_rm .R10 sampleAddr,
    .Pnop,
    .Prep_movsl,
    .Psbbl_rr .R10 .RCX,
    .Psqrtsd .XMM12 .XMM1,
    .Psubl_ri .R10 7,
    .Psubq_ri .R10 42,
    .Pmovq_ri .RDI 4294967295, .Pmovq_ri .RAX (I64.repr (-1)),
    .Pmovq_ri .RSI 0x0123456789abcdef, .Pjmptbl .RAX [.xH, .xH],
    .Pmovq_rm .RAX (.Addrmode none none (.inr (.xH, 0))),
    .Pmovb_mr (.Addrmode none none (.inr (.xH, I64.repr (-8)))) .RSI ]

private def sampleCfg : PrintAsmaux.Config :=
  { atomTable := fun _ => "func", symbol_is_relocatable := fun _ => true }

private def readPrinted (i : Instruction) : Option Instruction := do
  let st := (TargetPrinter.print_instruction i { cfg := sampleCfg }).2
  let ctx : Context :=
    { names := [("func", .xH)], plt := fun _ => true, labels := [(".L100", .xH)]
      tables := [(".L100", [.xH, .xH])]
      quads := [(".L100", Float.to_bits (Float.of_bits 0x3ff0000000000000))]
      words := [(".L100", Float32'.to_bits (Float32'.of_bits 0x3f800000))] }
  ATT.instruction ctx (hint i) ((st.buf.splitOn "\n").dropLast)

#guard (samples.filter fun i => readPrinted i != some i).isEmpty
#guard readPrinted (.Ptestq_ri .RAX 1) == none
#guard readPrinted (.Pmovls_rr .RAX) == none
#guard readPrinted (.Pallocframe 16 0 8) == none
#guard ATT.instruction {} .set ["setl %r8b", "movzbl %r8b, %r9d"] == none
#guard ATT.instruction {} .plain ["jmp .L100"] == none

#print axioms ATT.readCode_sound
#print axioms ATT.Reads.complete
#print axioms ATT.Reads.fetch
#print axioms ATT.Reads.unique
#print axioms ATT.gpr8_roundtrip
#print axioms ATT.gpr16_roundtrip
#print axioms ATT.gpr32_roundtrip
#print axioms ATT.gpr64_roundtrip
#print axioms ATT.xmm_roundtrip
#print axioms ATT.cond_roundtrip
#print axioms ATT.neg_cond_roundtrip
#print axioms allocate_alias
#print axioms temporary_fresh

end LCC.PrintAsmProof.Tests
