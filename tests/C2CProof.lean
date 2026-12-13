import LCC.Cfrontend.C2CProof
import LCC.Driver.FrontendHook

namespace LCC.Cfrontend.C2CProof.Tests
open Driver.FrontendHook

private def translated (body : String) : Option Translation :=
  match run {} "checked.c" ("int main(void) { " ++ body ++ " }") with
  | .ok (t, _) => some t
  | _ => none

private def check (body : String) (expected : Option Int32) : Bool :=
  match translated body with
  | none => false
  | some t =>
    let checked := checkedConvert initialEnvironment.1 t.unblockEvents t.cAst
      { debugState := t.elabState.debugState, attributeRegistry := t.elabState.attributeRegistry } {}
    validate t.cAst t.csyntax == expected && (checked.map fun x => x.2.2.2) == expected

#guard check "" (some 0)
#guard check "return 10 + -3 * 2;" (some 4)
#guard check "return ((5 | 1) << 12) ^ 3;" (some 20483)
#guard check "if (2 < 3) return ~0; return 7;" (some I32.mone)
#guard check "if (0) return 1 / 0; return 19;" (some 19)
#guard check "int a = 2; a = a + 3; if (a == 5) return 4;" (some 4)
#guard check "int a; a = 11; { int a = 2; a = 4; } return a;" (some 11)
#guard check "int a = 3; int b = 4; a = (a + b) * (a - b); return a;" (some (I32.repr (-7)))
#guard check "int a=4; a += 3; a *= 2; ++a; --a; return a;" (some 14)
#guard check "int a=27; a /= 3; a <<= 3; a %= 7; return a;" (some 2)
#guard check "int a=1; a /= 0; return 1;" none
#guard check "int a; a += 2; return 1;" none
#guard check "int a=4; a++; a++; a--; return a;" (some 5)
#guard check "int a; a++; return 1;" none
#guard check "int a=10; a--; switch(a) { case 9: a++; break; } return a;" (some 10)
#guard check "int a; a = 1 / 0; return 1;" none
#guard check "return 0 && (1 / 0);" (some 0)
#guard check "return 1 || (1 / 0);" (some 1)
#guard check "return (0 || 9) + (3 && 8);" (some 2)
#guard check "return ((1 ? 7 : 1 / 0) + (0 ? 1 / 0 : 2)) * 3;" (some 27)
#guard check "int a = 4; a = a ? (0, a + 2) : (1 / 0); return a;" (some 6)
#guard check "return 1 && 1 / 0;" none
#guard check "int x=1; switch(x){default:return 5;case 1:x=40;case 2:x=x+2;break;}return x;" (some 42)
#guard check "switch(-1){case 5:return 9;case -1:return 7;}return 2;" (some 7)
#guard check "switch(5){case 1:case 2:return 3;default:return 4;}return 0;" (some 4)
#guard check "switch(5){case 1:return 3;}return 8;" (some 8)
#guard check "return 1 / 0;" none
#guard check "return 1 << 32;" none
#guard check "int a; return a;" none
#guard check "return 2u;" none
#guard check "while (1) {}" none

-- A genuine C2C result paired with a different source must not be certified.
#guard match translated "return 3;", translated "return 4;" with
  | some a, some b => validate a.cAst b.csyntax == none
  | _, _ => false

#print axioms Writes.exits
#print axioms update_exits
#print axioms Writes.comma_exits
#print axioms post_exits
#print axioms evalStmt_exits
#print axioms evalTarget_sound
#print axioms validate_sound
#print axioms checkedConvert_sound
end LCC.Cfrontend.C2CProof.Tests
