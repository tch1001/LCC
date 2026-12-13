import LCC.Cparser.ElabProof
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Tests

#print axioms MatchStore.close
#print axioms MatchStore.declare
#print axioms MatchOutcome.close
#print axioms evalBlock_expand
#print axioms Update.lower
#print axioms TypedStmt.preserve
#print axioms TypedBlock.preserve
#print axioms TypedProgram.eval_eq
#print axioms validate_sound
#print axioms checkedElab_sound

private def initial : Elab.ElabState :=
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  { initial, gensym }

/-- The parser, Elab, diagnostic checkpoint, translation validator,
    Cabs evaluation and typed C evaluation all participate in each success. -/
def observe (text : String) : Option Int32 := do
  let .ok src := Parse.parse_string "test.c" text | none
  let (p, v) ← checkedElab src initial {}
  guard (evalProgram src == some v && CSemantics.evalProgram p == some v)
  return v

def check (body : String) (v : Int32) : Bool :=
  observe ("int main(void) { " ++ body ++ " }") == some v

#guard check "" 0
#guard observe "int main() { return 42; }" == some 42
#guard check "return 1 + 2 * (16 / 8);" 5
#guard check "int x; x = 5; int y = 7; x = y - x; return x;" 2
#guard check "int x = 010; int y = x + 0x10; return y;" 24
#guard check "int x = 3; if (x != 2) { x = 9; } else x = 6; return x;" 9
#guard check "int x = 1; if (x == 2) x = 9; else { ; x = 2; } return x;" 2
#guard check "if (0) return 1 / 0;" 0
#guard check "if (1) return 3; return 1 / 0;" 3
#guard check "1 + 2; return -7 / 2;" (I32.repr (-3))
#guard check "return (-7 % 2) + 4;" 3
#guard check "return 1 ? 22 : (1 << 32);" 22
#guard check "return (2 < 3 && 4 >= 5) || (5 > 4 && 0 <= 1);" 1
#guard check "return (0x7fffffff + 1) < 0;" 1
#guard check "return (~0 & 7) ^ (3 << 2);" 11
#guard check "return (int) (1, 3);" 3
#guard check "int x = 1; ++x; x++; x += 7; x *= x; return x;" 100
#guard check "int x = 8; x--; --x; x -= 1; x %= 4; return x;" 1
#guard check "int x = 4; x >>= 2; x <<= 3; x ^= 2; return x;" 10
#guard check "int x = 8; x &= 7; x |= 3; x /= 3; return x;" 1
#guard check "int x = 9; if (x > 2) { x *= x - 4; --x; } return x;" 44
#guard check "int a = 2, b = a + 3, c = a * b; return c;" 10
#guard check "int a, b, c = 9; a = c; b = a + c; return b;" 18
#guard check "int a = 1, b = 2; ++a; int x = a + b, y = x + b; return y;" 6

/-- Distinguish a typed but undefined path from a rejected translation.
    The checked entry point must return no certified value in either case. -/
def rejection (text : String) (typed : Bool) : Bool := Id.run do
  let .ok src := Parse.parse_string "test.c" text | return false
  let .ok ((p, _), _) := Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) {}
    | return false
  return validate src p == typed && (checkedElab src initial {}).isNone

#guard rejection "int main(void) { return 1 / 0; }" true
#guard rejection "int main(void) { return (-2147483647-1) / -1; }" true
#guard rejection "int main(void) { return 2 << -1; }" true
#guard rejection "int main(void) { int x; return x; }" true
#guard rejection "int main(void) { int x, y = x; return 3; }" true
#guard rejection "int main(void) { int x = 3, *y; return x; }" false
#guard rejection "int main(void) { int x = 1; return x++; }" false
#guard rejection "int main(void) { int x; ++x; return 9; }" true
#guard rejection "int main(void) { int x = 1; x /= 0; return 1; }" true
#guard rejection "int main(void) { return 123u; }" false
#guard rejection "int main(void) { int *p; return 1; }" false
#guard rejection "int main(void) { while (0) {} return 2; }" false
#guard rejection "int main(void) { return 3; return 4u; }" false
#guard rejection "int main(void) { if (0) return 3u; return 2; }" false
#guard rejection "int main(int x) { return x; }" false
#guard rejection "int other(void) { return 0; }" false
#guard check "int x = 0; { int x = 1; } return x;" 0
#guard check "int x = 1; { x++; int x = 8; x *= 4; } return x;" 2
#guard check "int x = 3; { int y = x; int x = y + 1; return x; }" 4
#guard check "int x = 5; { int a = x, b = 3; x += a * b; } return x;" 20
#guard check "int x = 3; { int y = 4; { int y = 6; x += y; } x += y; } return x;" 13
#guard check "{ int x = 1; } { int x = 2; } int x = 3; return x;" 3
#guard check "int a = 2; if (a) { int b = a; a *= b; } else { int c = 4; a = c; } return a;" 4
#guard check "int a = 0; if (a) { int b = 3; a = b; } else { int c = 9; a = c; } return a;" 9
#guard check "int x; if (0) { int x = 1; } int y = 2; x = y; return x;" 2
#guard check "int x = 5; { int x = 3; { int x = 4; x++; } x++; } return x;" 5
#guard rejection "int main(void) { int x = 2; { int x = x; return x; } }" true
#guard rejection "int main(void) { int x = 3; { int x; return x; } }" true
#guard rejection "int main(void) { int x = 3; { int y = x; int *p; } return x; }" false

private def tamper : Bool := Id.run do
  let .ok src := Parse.parse_string "test.c" "int main(void) { int x = 5; int y = 4; return x; }"
    | return false
  let some ([⟨.Gfundef f, l⟩], _) := checkedElab src initial {} | return false
  let .mk (.Sseq (.mk (.Sblock [sx, sy, ret]) k) tail) m := f.fd_body | return false
  let .Sdecl (.mk sto i ty init) := sx.sdesc | return false
  let .Sdecl (.mk _ j _ _) := sy.sdesc | return false
  let rejected := fun (body : List C.stmt) (final : C.stmt) =>
    !validate src [⟨.Gfundef { f with fd_body := .mk (.Sseq (.mk (.Sblock body) k) final) m }, l⟩]
  let wrongStamp := C.stmt.mk (.Sdecl (.mk sto {i with stamp := j.stamp} ty init)) k
  let wrongVar := C.stmt.mk (.Sreturn (some (.mk (.EVar j) intTy))) k
  return rejected [wrongStamp, sy, ret] tail && rejected [sx, sy, wrongVar] tail &&
    rejected [sx, sy, ret] wrongVar && rejected [sy, sx, ret] tail &&
    rejected [sx, sy] tail && !validate src [⟨.Gfundef { f with fd_vararg := true }, l⟩]

#guard tamper

/- Stamp identity must survive block exit, even when the closed binding
   was never read. Build a stale target using two disjoint scopes. -/
private def reusedStamp : Bool := Id.run do
  let .ok src := Parse.parse_string "scope.c"
    "int main(void) { { int x = 1; } int y = 2; return 5; }" | return false
  let some ([⟨.Gfundef f, l⟩], _) := checkedElab src initial {} | return false
  let .mk (.Sseq (.mk (.Sblock [innerBlock, sy, ret]) k) tail) m := f.fd_body | return false
  let .Sblock [sx] := innerBlock.sdesc | return false
  let .Sdecl (.mk _ i _ _) := sx.sdesc | return false
  let .Sdecl (.mk sto j ty init) := sy.sdesc | return false
  let sy' := C.stmt.mk (.Sdecl (.mk sto { j with stamp := i.stamp } ty init)) k
  let changed := C.stmt.mk (.Sseq (.mk (.Sblock [innerBlock, sy', ret]) k) tail) m
  return !validate src [⟨.Gfundef { f with fd_body := changed }, l⟩]

#guard reusedStamp

end LCC.Cparser.ElabProof.Tests
