import LCC.RISCV
namespace LCC.RISCV

#guard all_mregs.length == 58
#guard register_by_name "X31" == none
#guard register_by_name "X5" == some (.int 0)
#guard register_by_name "F31" == some (.fp 31)
#guard destroyed_at_call.length == 34
#guard (Model.rv32.proj_xtype .Xptr, Model.rv64.proj_xtype .Xptr) == (.Tint, .Tlong)
#guard loc_result .rv32 ⟨[], .Xlong, cc_default⟩ == .Twolong (.int 6) (.int 5)
#guard loc_result .rv64 ⟨[], .Xlong, cc_default⟩ == .One (.int 5)

private def eight := List.replicate 8 Xtype.Xint
private def locations (m : Model) (xs : List Xtype) (va : Option Int := none) :=
  loc_arguments m ⟨xs, .Xvoid, { cc_default with cc_vararg := va }⟩

#guard (locations .rv32 (eight.take 7 ++ [.Xlong, .Xlong])).drop 7 ==
  [.Twolong (.outgoing 0 .Tint) (.reg (.int 12)),
   .Twolong (.outgoing 3 .Tint) (.outgoing 2 .Tint)]
#guard (locations .rv32 (eight.take 7 ++ [.Xlong]) (some 7)).drop 7 ==
  [.Twolong (.outgoing 1 .Tint) (.outgoing 0 .Tint)]
#guard (locations .rv64 (eight ++ [.Xint, .Xint])).drop 8 ==
  [.One (.outgoing 0 .Tint), .One (.outgoing 2 .Tint)]
#guard (locations .rv32 [.Xint, .Xfloat, .Xint] (some 1)) ==
  [.One (.reg (.int 5)), .One (.reg (.fp 2)), .One (.reg (.int 9))]
#guard (locations .rv64 [.Xint, .Xfloat, .Xint] (some 1)) ==
  [.One (.reg (.int 5)), .One (.reg (.fp 1)), .One (.reg (.int 7))]
#guard (locations .rv32 (List.replicate 8 .Xfloat ++ eight.take 7 ++ [.Xfloat, .Xint])).drop 15 ==
  [.One (.reg (.fp 7)), .One (.outgoing 1 .Tint)]
#guard make_env .rv32 ⟨3, 2, 4, [.int 3, .fp 8]⟩ == ⟨48, 12, 16, 32, 20, 40, [.int 3, .fp 8]⟩
#guard make_env .rv64 ⟨3, 2, 4, [.int 3, .fp 8]⟩ == ⟨64, 16, 24, 48, 32, 56, [.int 3, .fp 8]⟩

#print axioms LCC.RISCV.loc_arguments_acceptable
#print axioms frame_env_ranges
#print axioms frame_env_aligned
#print axioms MReg.index_inj

private def addLeaf : Cminor.Function :=
  ⟨⟨[.Xint, .Xint], .Xint, cc_default⟩, [.xH, .xO .xH], [], 0,
   .Sreturn (some (.Ebinop .Oadd (.Evar .xH) (.Evar (.xO .xH))))⟩
private def wideLeaf : Cminor.Function :=
  ⟨⟨[], .Xlong, cc_default⟩, [], [], 0,
   .Sreturn (some (.Econst (.Olongconst 0x123456789abcdef0)))⟩
#guard compileLeaf .rv32 addLeaf == some
  [⟨.tmp 0, .mov (.arg 0)⟩, ⟨.tmp 1, .mov (.arg 1)⟩,
   ⟨.tmp 0, .alu .w .add (.tmp 1)⟩, ⟨.arg 0, .mov (.tmp 0)⟩]
#guard compileLeaf .rv32 wideLeaf == none
#guard compileLeaf .rv64 wideLeaf == some
  [⟨.tmp 0, .li64 0x123456789abcdef0⟩, ⟨.arg 0, .mov (.tmp 0)⟩]
#guard compileLeaf .rv64 {addLeaf with fn_sig := ⟨[.Xptr, .Xint], .Xint, cc_default⟩} == none
#guard compileLeaf .rv32 {addLeaf with fn_body := .Sreturn (some (.Econst (.Olongconst 1)))} == none
#guard compileLeaf .rv32 {addLeaf with fn_body := .Sreturn (some (.Eload .Mint32 (.Evar .xH)))} == none
#guard compileLeaf .rv32 {addLeaf with fn_stackspace := 1} == none

#print axioms loadimm32_correct
#print axioms loadimm64_correct
#print axioms run_binaryCode
#print axioms run_unaryCode
#print axioms selectBinary_correct
#print axioms translExpr_correct
#print axioms compileLeaf_correct

#guard emitInstruction .rv32 ⟨.tmp 0, .li64 1⟩ == none
#guard emitInstruction .rv32 ⟨.tmp 0, .alu .w .add (.tmp 1)⟩ == some "\tadd\tx5, x5, x6\n"
#guard emitInstruction .rv64 ⟨.tmp 0, .alu .w .add (.tmp 1)⟩ == some "\taddw\tx5, x5, x6\n"
#guard emitBlock .rv32 "bad\nlabel" [] == none
#guard IntegerC.parseType .rv32 [.SpecType .Tlong] == some ⟨.w, false⟩
#guard IntegerC.parseType .rv64 [.SpecType .Tlong] == some ⟨.l, false⟩
#guard IntegerC.parseType .rv32 [.SpecType .Tlong, .SpecType .Tlong] == none

#print axioms rv32_no_long

private def entryFunction : Cminor.Function :=
  ⟨signature_main, [], [], 0, .Sseq .Sskip (.Sreturn (some (.Econst (.Ointconst 42))))⟩
private def testProgram : Cminor.program :=
  ⟨[(.xH, .Gfun (.Internal entryFunction))], [.xH], .xH⟩
#guard (compileEntry .rv32 testProgram).map
    (fun c => run c (fun _ => .undef) (.arg 0)) == some (.word 42)
#guard (compileEntry .rv64 testProgram).map
    (fun c => run c (fun _ => .long 99) (.arg 0)) == some (.word 42)
#guard compileEntry .rv32 { testProgram with prog_main := .xO .xH } == none

#print axioms compileLeaf_call
#print axioms emitLeaf_call
#print axioms compileEntry_terminates

#guard FP.emit .double "mulsum" (.fused .madd (.arg 0) (.arg 1) (.arg 2)) |>.isSome
#guard FP.emit .single "diff" (.binary .sub (.arg 0) (.arg 1)) |>.isSome
#guard Float32'.to_bits (FP.Bin.eval .rv32 .single .div Float32'.zero Float32'.zero)
  == 0x7fc00000
#guard Float.to_bits (FP.Bin.eval .rv64 .double .div Float.zero Float.zero)
  == 0x7ff8000000000000
#guard Float.to_bits (FP.Un.eval .rv64 .double .neg (Float.of_bits 0x7ff8000000000123))
  == 0xfff8000000000123

#print axioms FP.canonicalPolicy
#print axioms FP.compile_correct


#guard SplitLong.literal "0x123456789abcdef0ULL" == some 0x123456789abcdef0
#guard SplitLong.literal "18446744073709551615LL" == none
#guard SplitLong.literal "99" == none
#print axioms SplitLong.abi
#guard emitInstruction .rv64 ⟨.tmp 0, .mulhu32 (.tmp 1)⟩ == none
#guard emitInstruction .rv32 ⟨.tmp 0, .mulhu32 (.tmp 1)⟩ == some "\tmulhu\tx5, x5, x6\n"
#print axioms SplitLong.decompose_mul
#print axioms SplitLong.operation_correct
#print axioms SplitLong.compile_correct
#guard SplitLong.selectCount (.Econst (.Ointconst 64)) == none
#guard SplitLong.selectCount (.Econst (.Ointconst 63)) == some 63
#print axioms SplitLong.shift_correct
#print axioms SplitLong.compileCminor_correct

private def splitFunction (args : List Xtype) : Cminor.Function :=
  ⟨⟨args, .Xlong, cc_default⟩, (List.range args.length).map (Pos.ofNat2 ∘ Nat.succ), [], 0,
    .Sreturn (some (.Econst (.Olongconst 42)))⟩
#guard (SplitLong.compileFunction (splitFunction [])).isSome
#guard (SplitLong.compileFunction (splitFunction [.Xlong, .Xlong])).isSome
#guard (SplitLong.compileFunction (splitFunction (List.replicate 4 .Xlong))).isSome
#guard (SplitLong.compileFunction (splitFunction (List.replicate 5 .Xlong))).isNone
#guard (SplitLong.compileFunction (splitFunction [.Xptr])).isNone
#print axioms Homogeneous.assign_agree
#print axioms SplitLong.compileFunction_call

private def fpFunction (args : List Xtype) : Cminor.Function :=
  ⟨⟨args, .Xsingle, cc_default⟩, (List.range args.length).map (Pos.ofNat2 ∘ Nat.succ), [], 0,
    .Sreturn (some (.Ebinop .Odivfs (.Evar .xH) (.Evar .xH)))⟩
#guard (FP.compileFunction .rv32 .single (fpFunction (List.replicate 8 .Xsingle))).isSome
#guard (FP.compileFunction .rv64 .single (fpFunction (List.replicate 9 .Xsingle))).isNone
#guard (FP.compileFunction .rv64 .single (fpFunction [.Xfloat])).isNone
#guard (FP.compileFunction .rv64 .double (fpFunction [.Xsingle])).isNone
#guard (FP.compileFunction .rv32 .single (fpFunction [])).isNone
#print axioms Homogeneous.compiled_call
#print axioms FP.Precision.same_value
#print axioms FP.compileCminor_correct
#print axioms FP.compileFunction_call
#print axioms FP.emitFunction_call

#guard emitInstruction .rv64 ⟨.arg 0, .test .w .seq (.arg 1) false⟩ ==
  some "\txor\tx10, x10, x11\n\tsltiu\tx10, x10, 1\n"
#guard emitInstruction .rv32 ⟨.arg 0, .test .w .sne (.arg 1) true⟩ ==
  some "\txor\tx10, x11, x10\n\tsltu\tx10, x0, x10\n"
#print axioms Physical.expand_correct

#guard Physical.arithmetic (7#32) (0#32) .div == 0xffffffff
#guard Physical.arithmetic (7#64) (0#64) .rem == 7
#guard Physical.arithmetic (3#32) (34#32) .sll == 12
#guard Physical.alu .rv64 .w .add 0x7fffffff 1 == 0xffffffff80000000
#guard Physical.alu .rv64 .l .add 0x7fffffff 1 == 0x80000000
#guard (compileEntry .rv64 testProgram).map
    (fun c => Physical.run .rv64 c (fun _ => 0x1234) (.arg 0)) == some 42
#guard (SplitLong.compileFunction (splitFunction [])).map
    (fun c => Physical.readPair (Physical.run .rv32 c (fun _ => -1)) 0) == some 42
#print axioms Physical.alu_correct
#print axioms Physical.run_correct
#print axioms Physical.emitLeaf_call
#print axioms Physical.compileEntry_terminates
#print axioms Physical.split_call

#print axioms TargetCall.internal
#print axioms FP.selectExpr_target
#print axioms FP.compileFunction_target
#guard (FP.compileFunction .rv32 .single (fpFunction [.Xsingle])).map
    (fun c => Float32'.to_bits (FP.run .rv32 .single
      (fun _ => Float32'.of_bits 0xff8000ab) c (fun _ => Float32'.zero) 0)) ==
      some 0x7fc00000
#guard (FP.compileFunction .rv64 .single (fpFunction [.Xsingle])).map
    (fun c => Float32'.to_bits (FP.run .rv64 .single
      (fun _ => Float32'.of_bits 0xff8000ab) c (fun _ => Float32'.zero) 0)) ==
      some 0x7fc00000

#guard (Target.Cminor.execute .rv32 testProgram 4).map Prod.fst == some 42
#guard (Target.Cminor.execute .rv64 testProgram 4).map Prod.fst == some 42
#guard (Target.Cminor.execute .rv32 testProgram 3).isNone
private def stuckProgram : Cminor.program :=
  let expr := Cminor.Expr.Ebinop .Odiv (.Econst (.Ointconst 3)) (.Econst (.Ointconst 0))
  let fn := { entryFunction with fn_body := .Sreturn (some expr) }
  ⟨[(.xH, .Gfun (.Internal fn))], [.xH], .xH⟩
#guard (compileEntry .rv32 stuckProgram).isSome
#guard (Target.Cminor.execute .rv32 stuckProgram 8).isNone
#guard (Target.Cminor.execute .rv64 stuckProgram 8).isNone
#print axioms TargetCall.Integer.independent
#print axioms TargetCall.Integer.evalIn_iff
#print axioms TargetCall.compileLeaf_target
#print axioms TargetCall.execute_entry
#print axioms SplitLong.compileFunction_target

private def mainSource := "int main(void) { return (int)((0xffffffffUL + 1UL) >> 16) - 7; }"
#guard (CheckedMain.compile .rv32 "main.i" mainSource).map (·.result) == some (-7)
#guard (CheckedMain.compile .rv64 "main.i" mainSource).map (·.result) == some 65529
#guard (CheckedMain.compile .rv32 "main.i" "int main(void) {return 4/0;}").isNone
#guard (CheckedMain.compile .rv64 "main.i" "int other(void) {return 1;}").isNone
#guard (CheckedMain.compile .rv32 "main.i" "int main(int x) {return x;}").isNone
#print axioms CheckedMain.compile_correct

#print axioms LargeConstant.expand_correct
#guard (LargeConstant.expand 0xffffffffffffffff).foldl LargeConstant.step 0x1234 ==
  0xffffffffffffffff
#guard ((emitInstruction .rv64 ⟨.tmp 0, .li64 0x123456789abcdef0⟩).map
    (fun text => !text.contains "\tli\t" && text.contains "\tslli\t")) == some true

#guard Encoding.encode [Encoding.ret] == [0x67, 0x80, 0, 0]
#guard Encoding.unpack 0x00b50533 == some (.reg false 10 0 10 11 0)
#guard Encoding.unpack 0xffffffff == none
#guard Encoding.decode [0x67, 0x80, 0] == none
#guard (Encoding.encodeBlock .rv32 [⟨.tmp 0, .li64 5⟩]).isNone
#guard (Encoding.checkedBytes .rv64 "main.i" mainSource).isSome
#print axioms Encoding.index_number
#print axioms Encoding.decode_encode
#print axioms Encoding.encode_injective
#print axioms Encoding.checkedBytes_fields

end LCC.RISCV
