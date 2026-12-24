/-
  Functions that write memory: the text `tests/elab/strings.c` with the
  functions of `string.h`, from its raw text to the Asm of the compiler, and
  its value in the source semantics, which is that of gcc.
  Run with a large thread stack.
-/
import LCC.Driver.Integration.ObjectWriter

open LCC LCC.Integration Cparser.CSemantics.Objects

#print axioms Reader.run_iff
#print axioms Writer.natural
#print axioms Writer.local
#print axioms Writer.properties
#print axioms agrees_writer
#print axioms agrees_strings
#print axioms Source.translateAsm_correct
#print axioms Source.translateAsm_writer

private def expected : String := "hello, world!! 14
1 1
1 2
2 3
3 4
[abc] [xxxxxxxxxxxxxxxxxxxxxxx]
1 1 0
0 1
world!! 7
ld!! 1 0
lo, world!! 1
4 2
def
42-x-03.14 10
truncat 14
-123 77 5 Qq
42-x-03.14 l truncat
"

private def env : Cparser.Preprocess.Env := { fuel := 100000 }

/-- The value of a text, and whether the checks up to the Asm accept it. -/
private def run (path : String) (n : Nat) : IO (Option (Int × String) × Bool) := do
  let source ← IO.FS.readFile path
  let candidate := (← IO.Process.output { cmd := "gcc", args := #["-E", "-P", path] }).stdout
  let value := Source.observe (Source.linked Strings.console.model) env path source n
  let accepted := (Source.translateAsm {} env path source candidate).isSome
  return (value.map fun (r, t) => (r.toInt, String.ofList ((Console.printed t).map Char.ofNat)), accepted)

#eval show IO Unit from do
  let (value, accepted) ← run "tests/elab/strings.c" 400
  unless value == some (35, expected) do throw (IO.userError s!"another value: {repr value}")
  unless accepted do throw (IO.userError "not accepted")
  IO.println "tests/elab/strings.c: 35 and its text, and accepted up to Asm"

/-! What has no value. -/

private def undefined (text : String) : IO Unit := do
  if (Source.observe (Source.linked Strings.console.model) env "u.c" text 200).isSome then
    throw (IO.userError s!"a value for {text}")

#eval undefined "void *memcpy(void *, const void *, unsigned long);
int main(void) { int a[2] = { 1, 2 }, b[1]; memcpy(b, a, sizeof a); return b[0]; }"
#eval undefined "char *strcpy(char *, const char *);
int main(void) { char a[3]; strcpy(a, \"abc\"); return a[0]; }"
#eval undefined "char *strcpy(char *, const char *);
int main(void) { strcpy(\"abc\", \"ab\"); return 0; }"
#eval undefined "void *memset(void *, int, unsigned long);
int main(void) { int a; int b = (memset(&a, 0, 4), a = 1) + (memset(&a, 1, 4), 0); return b; }"
#eval undefined "unsigned long strlen(const char *);
int main(void) { char a[2]; a[0] = 'x'; a[1] = 'y'; return strlen(a); }"
