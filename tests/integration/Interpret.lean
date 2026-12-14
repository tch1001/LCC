import LCC.Driver.Integration.Interpret

open LCC LCC.Integration

#print axioms Interpret.silent_runs
#print axioms Interpret.reference
#print axioms Interpret.check_sound
#print axioms Interpret.bytes_sound

private def checkAll (body : String) (fuel := 512) : Option LCC.Int32 :=
  let src := "#define INIT 40\nint main(void) {" ++ body ++ "}\n"
  withSourceBytes src.toUTF8 fun s => Interpret.check {} "main.c" s fuel

#guard checkAll "return INIT + 2;" == some 42
#guard checkAll "int a = INIT; a++; a++; return a;" == some 42
#guard checkAll "int x = 6; {int x = 0; ++x;} x *= 7; return x;" == some 42
#guard checkAll "if(0) return 1/0; else return INIT + 2;" == some 42
#guard checkAll "return -42;" == some (I32.repr (-42))
#guard checkAll "return INIT + 2;" 0 == none
#guard checkAll "int x; return x;" == none
#guard checkAll "return 1/0;" == none
#guard checkAll "return sizeof(long);" == none
#guard checkAll "while(1){}" == none
#guard checkAll "return 2 + ;" == none
#guard withSourceBytes (ByteArray.mk #[255]) (fun s => Interpret.check {} "bad.c" s 512) == none

#print axioms Interpret.Runs.initialized
#print axioms Interpret.bytes_initialized

private def checkEntry (source : String) (expected : Bool) : Bool := Id.run do
  let some text := Cparser.Preprocess.run {} source | return false
  let some c := capture {} "entry.c" text | return false
  return Target.all.all fun t => Id.run do
    let .ok q := Interpret.lower t c | return false
    return (Target.sourceEntry t c.tr.csyntax).isSome == expected &&
      (Target.Cminor.initial t q).isSome == expected

#guard checkEntry "#define K 40\nint main(void){int i = K; return i + 2;}\n" true
#guard checkEntry "int helper(void){return 42;}\n" false
