import LCC.Cparser.CSemantics
import LCC.Driver.FrontendHook

namespace LCC.Cparser.CSemantics.Tests

open Driver.FrontendHook

/-- Exercise both the typed Elab output and the frontend's real transform
    sequence. These are executable checks, separate from preservation proofs. -/
def observe (text : String) : Except String (Option Int32 × Option Int32) := do
  let ast ← Parse.parse_string "typed.c" text
  let (initial, gensym) := initialEnvironment
  let action : Diagnostics.Diag (Option Int32 × Option Int32) := do
    let (p, state) ← StateT.run (Elab.elab_file ast) { initial, gensym }
    Diagnostics.check_errors
    let tr ← transformWithDebug Clflags.defaultFlags initial state p
    return (evalProgram p, evalProgram tr.program)
  match Diagnostics.Diag.run action {} with
  | .error _ => .error "frontend failed"
  | .ok (result, _) => return result

def check (body : String) (expected : Option Int32) : Bool :=
  match observe ("int main(void) { " ++ body ++ " }") with
  | .ok (before, after) => before == expected && after == expected
  | _ => false

#guard check "" (some 0)
#guard check "return 10 + -3 * 2;" (some 4)
#guard check "int a = 2; a = a + 3; if (a == 5) return 4;" (some 4)
#guard check "int a; a = 11; { int a = 2; a = 4; } return a;" (some 11)
#guard check "return 0 && (1 / 0);" (some 0)
#guard check "return 1 || (1 / 0);" (some 1)
#guard check "return 1 ? 3 : (1 / 0);" (some 3)
#guard check "return (1 << 12) | 3;" (some 4099)
#guard check "return 1 / 0;" none
#guard check "return 1 << 32;" none
#guard check "int a; return a;" none
#guard check "return 2u;" none
#guard check "while (1) {}" none
#guard check "int x = 1; x++; ++x; x += 7; x *= x; return x;" (some 100)
#guard check "int x = 8; x--; --x; x -= 1; x %= 4; return x;" (some 1)
#guard check "int x = 4; x >>= 2; x <<= 3; x ^= 2; return x;" (some 10)
#guard check "int x = 8; x &= 7; x |= 3; x /= 3; return x;" (some 1)
#guard check "int x; ++x; return x;" none
#guard check "int x = 1; return x++;" none
#guard check "int x = 1; x /= 0; return 9;" none

end LCC.Cparser.CSemantics.Tests
