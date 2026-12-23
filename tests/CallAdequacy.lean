import LCC.Cparser.CallConservative

namespace LCC.Cparser.CSemantics.Calls.AdequacyTests

-- A recursive activation starts from its arguments alone, for any budget.
private def id (s : String) (n : Nat) : C.ident := ⟨s, n⟩
private def ret (e : C.exp) : C.stmt := ⟨.Sreturn (some e), ("", 0)⟩
private def var (i : C.ident) : C.exp := ⟨.EVar i, intTy⟩
private def one : C.exp := ⟨.EConst (.CInt 1 .IInt "1"), intTy⟩
private def self : C.fundef :=
  ⟨.Storage_default, false, id "f" 1, [], intTy, [(id "x" 2, intTy)], false, [],
    ret ⟨.EConditional (var (id "x" 2)) ⟨.ECall ⟨.EVar (id "f" 1), funTy [(id "x" 2, intTy)]⟩
      [⟨.EBinop .Osub (var (id "x" 2)) one intTy, intTy⟩], intTy⟩ one, intTy⟩⟩

example : Invokes [(1, self)] 1 [I32.one] I32.one :=
  invokes_iff.mpr ⟨3, by
    simp [call, runFun, enter, header, self, bindParams, guard, run, ret, evalExp, evalArgs, var,
      one, id, read, binary]
    decide⟩

#print axioms call_mono
#print axioms call_unique
#print axioms runProgram_mono
#print axioms returns_iff
#print axioms call_sound
#print axioms evaluates_iff
#print axioms executes_iff
#print axioms invokes_iff
#print axioms derives_iff
#print axioms Derives.unique
#print axioms run_pure
#print axioms runProgram_scoped

end LCC.Cparser.CSemantics.Calls.AdequacyTests
