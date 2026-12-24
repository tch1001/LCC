/-
  LCC — Lean C Compiler
  Port of CompCert `arm/SelectLong.vp`: the operations on 64-bit integers are
  those of `SplitLong`.
-/
import LCC.ARM.Upper.SplitLong

namespace LCC.ARM.Upper
namespace SelectLong

export SplitLong (longconst is_longconst intoflong longofint longofintu negl notl
  longoffloat floatoflong longofsingle singleoflong longuoffloat floatoflongu longuofsingle
  singleoflongu andl orl xorl shllimm shrluimm shrlimm shll shrlu shrl addl subl mullimm mull
  mullhu mullhs shrxlimm divlu_base modlu_base divls_base modls_base cmplu cmpl select_long)

end SelectLong
end LCC.ARM.Upper
