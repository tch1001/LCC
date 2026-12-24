/-
  Unedited C files from their raw text to the expanded Asm and to linked
  images. `translateRaw` and `translateImageRaw` are the functions of the
  theorems about all runs, `translateCodeRaw` and `translateCodeImageRaw`
  those for programs without a static bound on the stack, such as recursive
  ones. They run neither the text nor the target. With a budget an image that
  they refuse is given to `translateImageWith`, which runs the Asm once with
  the console functions. Units that call `malloc` are given to `translateHeapCode`
  and `translateHeapImage`, or to `translateHeapImageWith` if they call `free`.
  An image that is still refused is given to `translateWriterImage` with the
  functions of string.h, which write memory.
  `observe` then evaluates the text with the console functions, and by the
  theorems the Asm and the image have the same events and exit value. They go
  to `DIR/NAME.c.out`, if DIR is not `-`. For units with `malloc` it uses the
  functions of string.h too (`translateHeap_writer`). The headers for stdio and stdlib
  are small test files, as in tests/PreprocessCorpus.lean. Best compiled with
  tests/lean-native.sh.
  With SYSTEM_HEADERS=1 the headers and predefined macros are those of the
  installed system instead.
  usage: TextCorpus.lean BUDGET DIR (FILE.c IMAGE...)...
-/
import LCC.Driver.Integration.WriterImage
import LCC.Driver.PreprocessEnv

#print axioms LCC.Integration.Source.translateText_correct
#print axioms LCC.Integration.Source.translateText_behaviors
#print axioms LCC.Integration.Source.translateImage_correct
#print axioms LCC.Integration.Source.translateCode_correct
#print axioms LCC.Integration.Source.translateCodeImage_correct
#print axioms LCC.Integration.Source.translateRaw_correct
#print axioms LCC.Integration.Source.translateCodeRaw_correct
#print axioms LCC.Integration.Source.translateImageRaw_correct
#print axioms LCC.Integration.Source.translateCodeImageRaw_correct
#print axioms LCC.Integration.Source.translateImageWith_correct
#print axioms LCC.Integration.Source.translateHeap_writer
#print axioms LCC.Integration.Source.translateHeapCode_writer
#print axioms LCC.Integration.Source.translateHeapImage_correct
#print axioms LCC.Integration.Source.translateHeapImageStatic_correct
#print axioms LCC.Integration.Source.translateHeapImageWith_correct
#print axioms LCC.Integration.Source.translateWriterImage_correct
#print axioms LCC.Integration.Source.translateWriterImage_strings

open LCC LCC.Integration
open Cparser.CSemantics.Objects.Console (printed)

def result (r : LCC.Int32) (t : Trace) : ByteArray :=
  ⟨((printed t).map Nat.toUInt8).toArray⟩ ++ s!"exit {r.toInt}\n".toUTF8

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

/-- Each file with the images after it. -/
def units : List String → List (String × List String)
  | [] => []
  | a :: rest =>
    if a.endsWith ".c" then (a, rest.takeWhile (!·.endsWith ".c")) :: units rest else units rest

def main (args : List String) : IO Unit := do
  let budget :: dir :: files := args
    | throw (IO.userError "usage: TextCorpus.lean BUDGET DIR (FILE.c IMAGE...)...")
  let runtime := (← IO.getEnv "CCOMP_INCLUDE").getD "../runtime/include"
  let fixtures := "tests/preprocess/include"
  let headers ← [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures),
      ("stdlib.h", fixtures)].mapM fun (name, dir) => do
    return ("<" ++ name ++ ">", ← IO.FS.readFile (dir ++ "/" ++ name))
  let system := (← IO.getEnv "SYSTEM_HEADERS").isSome
  let small : Cparser.Preprocess.Env :=
    { headers, predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1),
        ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1), ("WAVE_LEVEL", 4)]
      aliases := [("__COMPCERT_WCHAR_TYPE__", "int"), ("WAVE_NAME", "sol")]
      fuel := 1000000 }
  for (path, images) in units files do
    let name := (path.splitOn "/").getLast!
    let source ← Driver.Preprocess.readText path
    let flags : Clflags := if system then
        { option_std := "c11", stdlib_path := ((System.FilePath.mk runtime).parent.getD ".").toString
          prepro_options := ["-DWAVE_LEVEL=4", "-DWAVE_NAME=sol"].reverse
          option_fstruct_passing := source.startsWith "// FLAGS: -fstruct-passing\n"
          option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
      else
      { use_standard_headers := false, option_std := "c11"
        prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime, "-DWAVE_LEVEL=4",
          "-DWAVE_NAME=sol"].reverse
        option_fstruct_passing := source.startsWith "// FLAGS: -fstruct-passing\n"
        option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
    let temps := flags.option_fstruct_passing
    let env ← if system then Driver.Preprocess.environment Configuration.defaultConfig flags path source
      else pure small
    let cmd :: gcc := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    let candidate := (← IO.Process.output {cmd, args := gcc.toArray}).stdout
    -- Without a static bound on the stack the theorem has a second case.
    let bounded := (Source.translateRaw { flags } env path source candidate temps).isSome
    let report (out : LCC.Int32 × Trace) : IO Unit := do
      IO.FS.writeBinFile s!"{dir}/{name}.out" (result out.1 out.2)
      say s!"{name} has a value"
    let value (X : Cparser.CSemantics.Objects.Model) := Source.observe (Source.linked X temps) env path source budget.toNat!
    let writer := Cparser.CSemantics.Objects.heap Cparser.CSemantics.Objects.Strings.console.model
    let writes (image : String) (exe : ByteArray) : IO Unit := do
      match Source.translateWriterImage Cparser.CSemantics.Objects.Strings.console { flags } env path source candidate
          exe budget.toNat! temps with
      | some (_, depth) => say s!"{name} {image} accepted after a run with functions that write, {depth} bytes of stack"
      | none => say s!"{name} {image} refused, with a run too"
    if !bounded && (Source.translateCodeRaw { flags } env path source candidate temps).isNone then
      if (Source.translateHeap { flags } env path source candidate temps).isSome then
        say s!"{name} accepted with malloc"
      else if (Source.translateHeapCode { flags } env path source candidate temps).isSome then
        say s!"{name} accepted with malloc without a bound on the stack"
      else
        say s!"{name} refused"
        continue
      for image in images do
        let exe ← IO.FS.readBinFile image
        let budget := budget.toNat!
        match Source.translateHeapImage { flags } env path source candidate exe temps with
        | some (i, _) =>
            if Source.freeless i.program then say s!"{name} {image} accepted"
            else say s!"{name} {image} accepted if `free` gets the start of a block"
        | none => say s!"{name} {image} not accepted without a run"
        if budget != 0 then
          match Source.translateHeapImageWith console { flags } env path source candidate exe budget temps with
          | some (_, depth) => say s!"{name} {image} accepted after a run, {depth} bytes of stack"
          | none => writes image exe
      if dir != "-" then
        match value writer with
        | some r => report r
        | none => say s!"{name} has no value within the budget"
    else
      say s!"{name} {if bounded then "accepted" else "accepted without a bound on the stack"}"
      for image in images do
        let exe ← IO.FS.readBinFile image
        let ok := if bounded then (Source.translateImageRaw { flags } env path source candidate exe temps).isSome
          else (Source.translateCodeImageRaw { flags } env path source candidate exe temps).isSome
        let budget := budget.toNat!
        if ok then say s!"{name} {image} accepted"
        else if budget == 0 then say s!"{name} {image} refused"
        else match Source.translateImageWith console { flags } env path source candidate exe budget temps with
          | some (_, depth) => say s!"{name} {image} accepted after a run, {depth} bytes of stack"
          | none => writes image exe
      if dir != "-" then
        match value console.model with
        | some r => report r
        | none =>
            let other := if (Source.translateHeapCode { flags } env path source candidate temps).isSome then value writer else none
            match other with
            | some r => report r
            | none => say s!"{name} has no value within the budget"
