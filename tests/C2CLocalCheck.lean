import LCC.Cfrontend.C2CLocalCheck

namespace LCC.Cfrontend.C2CProof.Direct.Tests
open Driver.FrontendHook Cparser

private def directLocal (body : String) (expected : Option Int32) (inGrammar := true) : Bool :=
  match run {} "locals.c" ("int main(void) { " ++ body ++ " }") with
  | .ok (t, _) =>
    localProgram t.cAst == inGrammar && CSemantics.evalProgram t.cAst == expected &&
      validate t.cAst t.csyntax == expected
  | _ => false

#guard directLocal "int a = 4; return a;" (some 4)
#guard directLocal "int a; a = 11; { int a = 2; a = 4; } return a;" (some 11)
#guard directLocal "int x=2; int y=5; x=y*x; if(x>y) y=x+2; return x+y;" (some 22)
#guard directLocal "int a=2, b=a+4; int c=b*a; c=c+(c<<1); return c;" (some 36)
#guard directLocal "int a = 0; int b; return a ? b : 7;" (some 7)
#guard directLocal "int a = 1; int b; return a || b;" (some 1)
#guard directLocal "int a = 0; int b; return a && b;" (some 0)
#guard directLocal "int a; return a;" none
#guard directLocal "int a = 0; int b = 1/a; return b;" none
#guard directLocal "int a = 4; a++; return a;" (some 5)
#guard directLocal "int a = 7; ++a; a--; --a; a++; return a;" (some 7)
#guard directLocal "int x=1, y=4; x+=2; x*=y; x-=2; x/=2; x%=4; return x;" (some 1)
#guard directLocal "int a=30; a&=3; a|=4; a^=2; a<<=3; a>>=2; return a;" (some 8)
#guard directLocal "int a=4; a/=0; return a;" none
#guard directLocal "int a; ++a; return a;" none
#guard directLocal "int x=1; switch(x){default:return 5;case 1:x=40;case 2:x+=2;break;}return x;" (some 42)
#guard directLocal "switch(-1){case 5:return 9;case -1:return 7;}return 2;" (some 7)
#guard directLocal "switch(5){case 1:case 2:return 3;default:return 4;}return 0;" (some 4)
#guard directLocal "switch(5){case 1:return 3;}return 8;" (some 8)
#guard directLocal "int a=2;switch(a){case 2:a++;default:++a;break;}return a;" (some 4)
#guard directLocal "int a = 4; while (a) { a--; } return a;" none false

private def bad (a b useId : C.ident) : C.program :=
  localUnit 0 ("", 0) [a, b] (.mk (.Sreturn (some (node (.EVar useId)))) ("", 0))

-- Renaming must supply distinct spellings, distinct stamps, and agreement
-- of each occurrence with the full declaration.
#guard !localProgram (bad ⟨"x", 1⟩ ⟨"x", 2⟩ ⟨"x", 1⟩)
#guard !localProgram (bad ⟨"x", 1⟩ ⟨"y", 1⟩ ⟨"x", 1⟩)
#guard !localProgram (bad ⟨"x", 1⟩ ⟨"y", 2⟩ ⟨"x", 2⟩)

#print axioms localInt_sound
#print axioms localEffect_sound
#print axioms localArm_sound
#print axioms localSwitch_sound
#print axioms localStmt_sound
#print axioms localIdentifiers_sound
#print axioms localBody_sound
#print axioms localProgram_sound
#print axioms convertLocal_correct

end LCC.Cfrontend.C2CProof.Direct.Tests
