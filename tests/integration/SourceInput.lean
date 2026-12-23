import LCC.Driver.Integration.SourceInput

namespace LCC.Integration.Source.InputTests

private def result (src candidate : String) (opts : Pipeline.Options := {}) (fuel := 256) :
    Option Int32 :=
  (Source.read scalars opts fuel {} "file.i" src candidate).map Prod.snd

private def check (src candidate : String) (opts : Pipeline.Options := {}) (fuel := 256) : Bool :=
  (result src candidate opts fuel).isSome

private def marked (src : String) := "# 101 \"other.h\"\n" ++ src
private def arithmetic := include_str "../c/02_arith.c"
private def goto := include_str "../c/06_goto.c"
private def recursion := include_str "../c/08_recursion.c"
private def longlong := include_str "../c/16_longlong.c"
private def unsigned := include_str "../c/17_unsigned.c"
private def shift := include_str "../c/32_shift_promote.c"
private def ternary := include_str "../c/34_ternary_comma.c"

#guard result (include_str "../c/01_return42.c") (marked (include_str "../c/01_return42.c")) == some 42
#guard result arithmetic (marked arithmetic) == some 30
#guard result (include_str "../c/03_if_while.c") (marked (include_str "../c/03_if_while.c")) == some 83
#guard result (include_str "../c/04_for_break_continue.c")
  (marked (include_str "../c/04_for_break_continue.c")) == some 100
#guard result (include_str "../c/05_switch.c") (marked (include_str "../c/05_switch.c")) == some 83
#guard result goto (marked goto) == some 85
#guard result (include_str "../c/07_args.c") (marked (include_str "../c/07_args.c")) == some 82
#guard result recursion (marked recursion) == some 85
#guard result longlong (marked longlong) == some 34
#guard result unsigned (marked unsigned) == some 84
#guard result shift (marked shift) == some 71
#guard result ternary (marked ternary) == some 72
#guard !check goto longlong
#guard !check unsigned (marked shift)
-- The budget bounds loops, jumps and the depth of calls.
#guard !check recursion (marked recursion) {} 5
#guard !check recursion recursion {flags := {main_function_name := "fib"}}
#guard !check ternary (ternary ++ "int x;\n")
#guard !check "int main(void){int x=1;return x++ + x;}\n" "int main(void){int x=1;return x++ + x;}\n"

#print axioms Returns.unique
#print axioms observe_iff
#print axioms read_sound
#print axioms Input.sourceReturn
#print axioms Input.typed
#print axioms Input.typed_iff
#print axioms Input.parsed
#print axioms read_unique

end LCC.Integration.Source.InputTests
