/-
  Unedited C files from their raw text to the expanded Asm and to linked
  images. `translateRaw` and `translateImageRaw` are the functions of the
  theorems about all runs, `translateCodeRaw` and `translateCodeImageRaw`
  those for programs without a static bound on the stack, such as recursive
  ones. They run neither the text nor the target. With a budget an image that
  they refuse is given to `translateImageWith`, which runs the Asm once with
  the console functions. Units that call `malloc` are given to `translateHeapCode`
  and `translateHeapImage`, or to `translateHeapImageWith` if they call `free`.
  If the text has a value only with the functions of string.h, which write
  memory, this run is that of `translateWriterImage`. If it has none within the
  budget, there is no run: its theorem would have no case.
  For an accepted image the test also asks whether its imports allow functions
  that obey the contract of the library (`shareable`, `composable`), which is
  the premise of the `_performs` theorems, and says so if they do not.
  `observe` evaluates the text with the console functions, and by the
  theorems the Asm and the image have the same events and exit value. They go
  to `DIR/NAME.c.out`, if DIR is not `-`. For units with `malloc` it uses the
  functions of string.h too (`translateHeap_writer`). The headers for stdio and stdlib
  are small test files, as in tests/PreprocessCorpus.lean. Best compiled with
  tests/lean-native.sh.
  With SYSTEM_HEADERS=1 the headers and predefined macros are those of the
  installed system instead.
  usage: TextCorpus.lean BUDGET DIR (FILE.c IMAGE...)...
-/
import LCC.Driver.Integration.TextPerforms
import LCC.Driver.Integration.TextExit
import LCC.Driver.Integration.TextStarts
import LCC.Driver.Integration.TextBehaviors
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
#print axioms LCC.Integration.Source.translateWriterImage_performs
#print axioms LCC.Integration.Source.translateImageRaw_performs
#print axioms LCC.Integration.Source.translateHeapImageStatic_performs
#print axioms LCC.Integration.Source.translateHeapImageWith_performs
#print axioms LCC.Integration.Source.translateRaw_behaviors
#print axioms LCC.Integration.Source.translateHeap_behaviors
#print axioms LCC.Integration.Source.translateHeap_writer_behaviors
#print axioms LCC.Integration.Source.translateWriterImage_exits
#print axioms LCC.Integration.Source.translateImageRaw_exits
#print axioms LCC.Binary.Calls.Answers.until
#print axioms LCC.Integration.Source.translateImageRaw_starts
#print axioms LCC.Integration.Source.translateImageWith_starts
#print axioms LCC.Integration.Source.translateHeapImageStatic_starts
#print axioms LCC.Integration.Source.translateHeapImageWith_starts
#print axioms LCC.Integration.Source.translateWriterImage_starts
#print axioms LCC.Integration.Source.translateImageRaw_bootable
#print axioms LCC.Integration.Source.translateWriterImage_bootable
#print axioms LCC.Integration.Source.translateImageRaw_launches
#print axioms LCC.Integration.Source.translateImageWith_launches
#print axioms LCC.Integration.Source.translateHeapImageStatic_launches
#print axioms LCC.Integration.Source.translateHeapImageWith_launches
#print axioms LCC.Integration.Source.translateWriterImage_launches

-- The cut of a trace at the first mark of `exit` or `abort`.
section
open LCC LCC.Cparser.CSemantics.Objects.Exit
private def shown : Event := .Event_annot "printf" [.EVint (LCC.I32.repr 65)]
#guard (ended (LCC.I32.repr 7) [shown, .Event_annot "exit" [.EVint (LCC.I32.repr 3)], shown]).2 = .exited (LCC.I32.repr 3)
#guard (ended (LCC.I32.repr 7) [shown, .Event_annot "exit" [.EVint (LCC.I32.repr 3)], shown]).1.length = 1
#guard (ended (LCC.I32.repr 7) [shown, shown, .Event_annot "abort" [], .Event_annot "exit" [.EVint (LCC.I32.repr 3)]]).2 = .aborted
#guard (ended (LCC.I32.repr 7) [shown, shown]) = ([shown, shown], .returned (LCC.I32.repr 7))
-- An event of another function with this name in its text is no mark.
#guard (ended (LCC.I32.repr 7) [.Event_annot "exit" [], .Event_annot "abort" [.EVint (LCC.I32.repr 1)]]).2 = .returned (LCC.I32.repr 7)
end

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
  let forced := ((← IO.getEnv "TEXT_FLAGS").getD "").splitOn " "
  for (path, images) in units files do
    let name := (path.splitOn "/").getLast!
    let source ← Driver.Preprocess.readText path
    let passing := source.startsWith "// FLAGS: -fstruct-passing\n" || forced.contains "-fstruct-passing"
    let flags : Clflags := if system then
        { option_std := "c11", stdlib_path := ((System.FilePath.mk runtime).parent.getD ".").toString
          prepro_options := ["-DWAVE_LEVEL=4", "-DWAVE_NAME=sol"].reverse
          option_fstruct_passing := passing
          option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
      else
      { use_standard_headers := false, option_std := "c11"
        prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime, "-DWAVE_LEVEL=4",
          "-DWAVE_NAME=sol"].reverse
        option_fstruct_passing := passing
        option_funstructured_switch := source.startsWith "// FLAGS: -funstructured-switch\n" }
    let env ← if system then Driver.Preprocess.environment Configuration.defaultConfig flags path source
      else pure small
    let cmd :: gcc := Frontend.preprocess_command Configuration.defaultConfig flags path
      | throw (IO.userError "empty preprocessing command")
    let candidate := (← IO.Process.output {cmd, args := gcc.toArray}).stdout
    /- The semantics with temporary objects is that of units compiled with
       -fstruct-passing. Without the option it is taken if the other one
       refuses the unit: it also has compound literals. -/
    let temps := flags.option_fstruct_passing ||
      (Source.translateCodeRaw { flags } env path source candidate false).isNone &&
      (Source.translateHeapCode { flags } env path source candidate false).isNone &&
      ((Source.translateCodeRaw { flags } env path source candidate true).isSome ||
        (Source.translateHeapCode { flags } env path source candidate true).isSome)
    -- Without a static bound on the stack the theorem has a second case.
    let bounded := (Source.translateRaw { flags } env path source candidate temps).isSome
    let report (out : LCC.Int32 × Trace) : IO Unit := do
      IO.FS.writeBinFile s!"{dir}/{name}.out" (result out.1 out.2)
      say s!"{name} has a value"
    let value (X : Cparser.CSemantics.Objects.Model) := Source.observe (Source.linked X temps) env path source budget.toNat!
    let writer := Cparser.CSemantics.Objects.heap Cparser.CSemantics.Objects.Strings.console.model
    let reads : Thunk _ := .mk fun _ => value (Cparser.CSemantics.Objects.heap console.model)
    let writes : Thunk _ := .mk fun _ => value writer
    /- `exit` and `abort` as functions that make a mark and return. Only the
       events before the first mark, and the mark, are about a real run. -/
    let exits : Thunk _ := .mk fun _ =>
      if (Source.translateHeapCode { flags } env path source candidate temps).isSome then
        value (Cparser.CSemantics.Objects.heap Cparser.CSemantics.Objects.Exit.console.model)
      else none
    let ending : IO Unit := do
      -- Without functions that write or allocate the theorem needs no run (`translateImageRaw_exits`).
      let plain := value Cparser.CSemantics.Objects.Exit.reads.model
      let kind := if plain.isSome then "" else ", with functions that write or allocate"
      match (if plain.isSome then plain else exits.get) with
      | some (r, t) =>
          match Cparser.CSemantics.Objects.Exit.ended r t with
          | (u, .returned r) => report (r, u)
          | (u, .exited n) =>
              IO.FS.writeBinFile s!"{dir}/{name}.out" (result (LCC.I32.repr (n.toInt % 256)) u)
              say s!"{name} has a value up to `exit`{kind}"
          | (u, .aborted) =>
              IO.FS.writeBinFile s!"{dir}/{name}.out" (result (LCC.I32.repr 134) u)
              say s!"{name} has a value up to `abort`{kind}"
      | none => say s!"{name} has no value within the budget"
    /- One run of the Asm with functions under which the text has a value. -/
    let runs (image : String) (exe : ByteArray)
        (check : Unit → Option (LCC.Binary.Calls.Image × Nat)) : IO Unit := do
      let (kind, found) := if reads.get.isSome then ("", check ()) else if writes.get.isSome then
          (" with functions that write", Source.translateWriterImage Cparser.CSemantics.Objects.Strings.console
            { flags } env path source candidate exe budget.toNat! temps)
        else if exits.get.isSome then
          (" with an `exit` that returns", Source.translateWriterImage Cparser.CSemantics.Objects.Exit.console
            { flags } env path source candidate exe budget.toNat! temps)
        else ("", none)
      if let some (i, _) := found then
        unless if reads.get.isSome then LCC.Binary.Calls.shareable i.imports else LCC.Binary.Calls.composable i.imports do
          say s!"{name} {image} may not have a C library, by its imports"
      match found with
      | some (_, depth) => say s!"{name} {image} accepted after a run{kind}, {depth} bytes of stack"
      | none =>
          if writes.get.isSome || exits.get.isSome then say s!"{name} {image} not accepted after a run{kind}"
          else say s!"{name} {image}: a run says nothing, since the text has no value"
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
        match Source.translateHeapImage { flags } env path source candidate exe temps with
        | some (i, _) =>
            unless LCC.Binary.Calls.shareable i.imports do
              say s!"{name} {image} may not have a C library, by its imports"
            if Source.freeless i.program then say s!"{name} {image} accepted"
            else say s!"{name} {image} accepted if `free` gets the start of a block"
        | none => say s!"{name} {image} not accepted without a run"
        if budget != "0" then runs image exe fun _ =>
          Source.translateHeapImageWith console { flags } env path source candidate exe budget.toNat! temps
      if dir != "-" then
        match writes.get with
        | some r => report r
        | none => ending
    else
      say s!"{name} {if bounded then "accepted" else "accepted without a bound on the stack"}"
      for image in images do
        let exe ← IO.FS.readBinFile image
        let found := if bounded then Source.translateImageRaw { flags } env path source candidate exe temps
          else (Source.translateCodeImageRaw { flags } env path source candidate exe temps).map (·.1)
        if let some i := found then
          unless LCC.Binary.Calls.shareable i.imports do
            say s!"{name} {image} may not have a C library, by its imports"
          say s!"{name} {image} accepted"
        else
          say s!"{name} {image} not accepted without a run"
          if budget != "0" then
            /- The check for units with `malloc` runs the Asm a second time and so excludes that it runs out
               of stack (`translateHeapImageWith_starts`). Where only the other one accepts, the theorem is
               `translateImageWith_starts`, which keeps this case. -/
            let weak (_ : Unit) :=
              Source.translateImageWith console { flags } env path source candidate exe budget.toNat! temps
            let sure : Option (LCC.Binary.Calls.Image × Nat) := if reads.get.isSome then
                Source.translateHeapImageWith console { flags } env path source candidate exe budget.toNat! temps
              else none
            if reads.get.isSome && sure.isNone && (weak ()).isSome then
              say s!"{name} {image} needs the case of a stack overflow"
            runs image exe fun _ => if sure.isSome then sure else weak ()
      if dir != "-" then
        match value console.model with
        | some r => report r
        | none =>
            let other := if (Source.translateHeapCode { flags } env path source candidate temps).isSome then writes.get else none
            match other with
            | some r => report r
            | none => ending
