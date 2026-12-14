import LCC.Driver.Integration.CheckedSource

open LCC LCC.Integration

#print axioms CheckedSource.emit_preserves
#print axioms CheckedSource.verify_preserves
#print axioms CheckedSource.candidate_preserves
#print axioms CheckedSource.candidate_iff
#print axioms CheckedSource.candidate_sound
#print axioms CheckedSource.verify_sound
#print axioms CheckedSource.emit_sound

private def emit (s : String) := CheckedSource.emit {} 1024 {} "example.c" s

#guard (emit (include_str "../c/01_return42.c")).isSome
#guard (emit (include_str "../c/02_arith.c")).isSome
#guard (emit (include_str "../c/03_if_while.c")).isSome
#guard (emit (include_str "../c/04_for_break_continue.c")).isSome
#guard (emit "int main(void){int x; while(x){--x;} return x;}\n").isNone
#guard (emit "int main(void){while(1){} return 0;}\n").isNone
