import LCC.Backend.PrinterViews
import LCC.X86.PrinterEffects
import LCC.Driver.PipelineTest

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

private def mainProgram (code : Asm.code) : Asm.program :=
  ⟨[(.xH, .Gfun (.Internal ⟨signature_main, code⟩))], [.xH], .xH⟩

private def program : Asm.program :=
  mainProgram (samples ++ [.Paddq_ri .RDX 0x123456789abcdef,
    .Pandq_ri .RCX 0x123456789abcdef, .Pcmpq_ri .R8 0x123456789abcdef,
    .Pjcc .Cond_g (.xO .xH), .Plabel (.xO .xH), .Pret])

private def output := PrintAsm.renderProgram sampleCfg program
#guard check sampleCfg program output
#guard checkedRender sampleCfg program == some output

private def altered (cfg : PrintAsmaux.Config) (p : Asm.program)
    (s old new : String) : Bool :=
  s.contains old && !check cfg p (s.replace old new)

#guard altered sampleCfg program output "%r10d" "%r11d"
#guard altered sampleCfg program output "7, %r10d" "8, %r10d"
#guard altered sampleCfg program output "0x89abcdef" "0x89abcdee"
#guard altered sampleCfg program output "0x3ff00000" "0xbff00000"
#guard altered sampleCfg program output "0x3f800000" "0x3f800001"
#guard altered sampleCfg program output "\t.cfi_adjust_cfa_offset\t7" "\t.cfi_adjust_cfa_offset\t8"
#guard altered sampleCfg program output "\t.globl func\n" ""
#guard altered sampleCfg program output ".align\t16" ".align\t8"
#guard altered sampleCfg program output "- .L" "+ .L"
#guard altered sampleCfg program output "%rdx, 4)" "%rsi, 4)" ||
  altered sampleCfg program output "%r10, 4)" "%rsi, 4)"
#guard altered sampleCfg program output "0x7FFFFFFF," "0x0,"
#guard altered sampleCfg program output "func@PLT" "func"
#guard altered sampleCfg program output "@GOTPCREL" ""
#guard altered sampleCfg program output ".note.GNU-stack" ".note.foo"
#guard !check sampleCfg program (output ++ "\t.text\n")
#guard checkedRender { sampleCfg with option_g := true } program == none
#guard checkedRender { sampleCfg with system := "macos" } program == none
#guard checkedRender sampleCfg (mainProgram [.Pallocframe 16 0 8, .Pret]) == none
#guard checkedRender sampleCfg (mainProgram [.Pmovls_rr .RAX, .Pret]) == none
#guard checkedRender sampleCfg (mainProgram [.Ptestq_ri .RAX 7]) == none
#guard checkedRender sampleCfg (mainProgram [.Pjmp_l .xH]) == none
#guard checkedRender sampleCfg (mainProgram [.Plabel .xH, .Plabel .xH]) == none
#guard checkedRender { sampleCfg with atomTable := fun _ => "foo:\n\tret\nbar" } program == none

private def dataCfg : PrintAsmaux.Config :=
  { atomTable := fun id => "sym" ++ toString id.toNat
    atom_is_static := fun id => id.toNat == 3 || id.toNat == 4
    atom_literal := fun id => if id.toNat == 3 then .String_literal else .No_literal
    var_section := fun id => match id.toNat with
      | 2 => some (.Section_const .Init_reloc)
      | 3 => some (.Section_string 1)
      | 4 | 5 => some (.Section_data .Uninit)
      | _ => none }

private def dataProgram : Asm.program :=
  ⟨[(.xH, .Gfun (.Internal ⟨signature_main, [.Pmovl_ri .RAX 1, .Pret]⟩)),
    (Pos.ofNat 2, .Gvar ⟨(),
      [.Init_int8 127, .Init_int16 65535, .Init_int32 0xffffffff,
       .Init_int64 0xfedcba9876543210, .Init_space 5,
       .Init_float32 (Float32'.of_bits 0x7f800000),
       .Init_float64 (Float.of_bits 0xfff8000000000001),
       .Init_addrof .xH (I64.repr (-8))], true, false⟩),
    (Pos.ofNat 3, .Gvar ⟨(), [65, 34, 92, 0, 255, 0].map (fun n => .Init_int8 n), true, false⟩),
    (Pos.ofNat 4, .Gvar ⟨(), [.Init_space 16], false, true⟩),
    (Pos.ofNat 5, .Gvar ⟨(), [.Init_space 8], false, false⟩),
    (Pos.ofNat 6, .Gvar ⟨(), [], false, true⟩),
    (Pos.ofNat 7, .Gfun (.External (.EF_external "sym7" signature_main)))],
    [.xH, Pos.ofNat 2, Pos.ofNat 5, Pos.ofNat 6, Pos.ofNat 7], .xH⟩

private def dataOutput := PrintAsm.renderProgram dataCfg dataProgram
#guard check dataCfg dataProgram dataOutput
#guard (checkedRender { dataCfg with option_fcommon := false } dataProgram).isSome
#guard altered dataCfg dataProgram dataOutput "0x76543210" "0xfedcba98"
#guard altered dataCfg dataProgram dataOutput "\\377" "\\376"
#guard altered dataCfg dataProgram dataOutput "sym1 + -8" "sym1 + 8"
#guard altered dataCfg dataProgram dataOutput ".local\tsym4" ".globl\tsym4"
#guard altered dataCfg dataProgram dataOutput "sym5, 8, 8" "sym5, 9, 8"
#guard altered dataCfg dataProgram dataOutput ".data.rel.ro" ".rodata"
#guard altered dataCfg dataProgram dataOutput "@object" "@function"

/-- End-to-end non-debug fixture from the real driver, using its exact
    compilation, expansion, atom table and printer configuration. -/
private def pipelineCheck : Bool := Id.run do
  let opts : Pipeline.Options := {}
  let atoms := PipelineTest.atoms
  let .ok p := PipelineTest.program | return false
  let .ok a := (Pipeline.compile_csyntaxTrace p atoms opts).outcome | return false
  let result :=
    letI : CompilerOptions := Clflags.compilerOptions opts.flags
    letI : Asmexpandaux.InternStringOracle := Atoms.Table.toOracle atoms
    Asmexpand.expand_program (hooks := {}) a
  let .ok expanded := result | return false
  let cfg := Pipeline.printerConfig (Pipeline.withExpanderAtoms atoms) opts
  return checkedRender cfg expanded == some PipelineTest.assemblyText

#guard pipelineCheck

private def narrow : Asm.program :=
  mainProgram [.Pmovq_ri .RAX 0x123456789abcdef0, .Pmovls_rr .RAX,
    .Pmovl_ri .RDX 42, .Pmovls_rr .R9, .Pret]

private def narrowText := PrintAsm.renderProgram sampleCfg narrow
#guard !check sampleCfg narrow narrowText
#guard Views.validate sampleCfg narrow narrowText
#guard Views.render sampleCfg narrow == some narrowText
#guard !Views.validate sampleCfg narrow (narrowText.replace "$42" "$43")
#guard !Views.validate sampleCfg narrow (narrowText.replace "%rax" "%rdx")
#guard Views.render sampleCfg (mainProgram [.Pmovls_rr .RAX, .Ptestq_ri .RAX 1]) == none
#guard Views.restoreCode [some .RAX, none] [] == none
#guard Views.restoreCode [some .RAX] [.Pret] == none

#guard altered sampleCfg program output "\t.cfi_startproc\n" ""
#guard altered sampleCfg program output "\t.cfi_endproc\n" "\tnop\n"
#guard altered sampleCfg program output "\t.size\tfunc, . - func" "\t.size\tfunc, 8"
#guard altered dataCfg dataProgram dataOutput ".comm\tsym4, 16, 8" ".comm\tsym4, 16, 4"
#guard altered dataCfg dataProgram dataOutput "sym2, . - sym2" "sym2, . - sym3"
#guard checkedRender { sampleCfg with atom_is_iso_inline_definition := fun _ => true }
  (mainProgram [.Pret]) == none

#guard Effects.selectMove 0xffffffff == .movl 0xffffffff
#guard Effects.selectMove (I64.repr (-2147483648)) == .movq 0x80000000
#guard Effects.selectMove (I64.repr (-2147483649)) == .movabsq (I64.repr (-2147483649))
#guard Effects.tableDestination 0x1000 [0x7fffffff, 0xfffffff0] 1 == some 0xff0
#guard Effects.tableDestination 0x1000 [0x7fffffff, 0xfffffff0] 2 == none

#print axioms Effects.flags_ints
#print axioms Effects.flags_longs
#print axioms Effects.flags_floats
#print axioms Effects.flags_singles
#print axioms Effects.emitted_move
#print axioms Effects.emitted_branch
#print axioms Effects.emitted_set
#print axioms Effects.branch_labels_distinct
#print axioms Effects.tableDestination_correct
#print axioms ELF.decode_function
#print axioms ELF.decode_object
#print axioms check_fetch
#print axioms printed_fetch
#print axioms printed_object
#print axioms Views.visible_fetch
#print axioms Views.printed_visible_fetch
#print axioms Views.printed_object
#print axioms PrintAsm.renderProgram_congr
#print axioms Views.print_instructions_erase
#print axioms Views.render_erase
#print axioms Views.lowword_step
#print axioms Views.restoreCode_erase
#print axioms Views.validate_sound
#print axioms Views.render_sound
#print axioms check_sound
#print axioms check_iff
#print axioms checkedRender_iff
#print axioms checked_injective
#print axioms checkedRender_roundtrip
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
