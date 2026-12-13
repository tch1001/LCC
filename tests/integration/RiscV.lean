import LCC.Driver.Integration.RiscV
open LCC LCC.Integration.RiscV

#print axioms supported_sound
#print axioms lower_sound
#print axioms adapter_sound
#print axioms sound

private def test (t : RISCV.Model) (body : String) : Option LCC.Int32 :=
  let src := "#define K 40\nint main(void) { return " ++ body ++ "; }\n"
  (compile t {} "expr.c" src).map (·.result)

#guard test .rv32 "K + 2" == some 42
#guard test .rv64 "K + 2" == some 42
#guard test .rv32 "(~K ^ 3) + -4" == some (I32.repr (-48))
#guard test .rv64 "K * (9 - 8) + (K > 9) + (K <= 40)" == some 42
#guard test .rv32 "0x2a | (2 & 1)" == some 42
#guard test .rv64 "0x2a | (2 & 1)" == some 42
#guard test .rv32 "1/0" == none
#guard test .rv64 "1u" == none
#guard test .rv32 "0x80000000" == none
#guard test .rv64 "sizeof(long)" == none
#guard test .rv64 "K; return 1" == none
