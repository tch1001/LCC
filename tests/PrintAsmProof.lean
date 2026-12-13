import LCC.X86.ATT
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
