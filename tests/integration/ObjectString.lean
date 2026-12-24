/-
  Functions that write memory: the text `tests/elab/strings.c` with the
  functions of `string.h`, from its raw text to the expanded Asm of the
  compiler, and its value in the source semantics, which is that of gcc. The
  expanded code is also run, with the same result as the theorem says.
  Run with a large thread stack.
-/
import LCC.Driver.Integration.WriterImage

open LCC LCC.Integration Cparser.CSemantics.Objects

#print axioms Reader.run_iff
#print axioms Writer.natural
#print axioms Writer.local
#print axioms Writer.properties
#print axioms agrees_writer
#print axioms agrees_strings
#print axioms Source.translateAsm_correct
#print axioms Source.translateAsm_writer
#print axioms AsmexpandProof.Open.change_sem
#print axioms ExpandedCompiler.write_backward
#print axioms ExpandedCompiler.write_terminates_or_overflows
#print axioms Source.translateHeap_correct
#print axioms Source.translateHeapCode_correct
#print axioms Source.translateHeap_writer
#print axioms Source.translateHeapCode_writer
#print axioms Source.translateWriterImage_correct
#print axioms Source.translateWriterImage_strings
#print axioms Source.translateWriterImage_performs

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

open AsmexpandProof in
private partial def follow (H : Raw.Marks) (q : Asm.program) (s : Asm.State) (t : Trace) : Option (LCC.Int32 × Trace) :=
  let ge := Genv.globalenv q
  match exitAt ge.genv_next s with
  | some r => some (r, t)
  | none => do
    let (s, u) ← Write.tick (Open.change Strings.console) H ge s
    follow H q s (t ++ u)

private def shown (value : Option (LCC.Int32 × Trace)) : Option (Int × String) :=
  value.map fun (r, t) => (r.toInt, String.ofList ((Console.printed t).map Char.ofNat))

/-- The value of a text, and that of its expanded code if the checks accept it. -/
private def run (path : String) (n : Nat) : IO (Option (Int × String) × Option (Int × String)) := do
  let source ← IO.FS.readFile path
  let candidate := (← IO.Process.output { cmd := "gcc", args := #["-E", "-P", path] }).stdout
  let value := Source.observe (Source.linked (Cparser.CSemantics.Objects.heap Strings.console.model)) env path source n
  unless (Source.translateAsm {} env path source candidate).isSome do throw (IO.userError "no Asm")
  let some (_, p, q, _) := Source.translateHeap {} env path source candidate | throw (IO.userError "not accepted")
  let some s := AsmexpandProof.start q | throw (IO.userError "no start")
  return (shown value, shown (follow (AsmexpandProof.Static.marks p) q s []))

#eval show IO Unit from do
  let (value, code) ← run "tests/elab/strings.c" 400
  unless value == some (35, expected) do throw (IO.userError s!"another value: {repr value}")
  unless code == value do throw (IO.userError s!"the code has another value: {repr code}")
  IO.println "tests/elab/strings.c: 35 and its text, in the source and in the expanded code"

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
