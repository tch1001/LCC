/-
  Compiles an unedited C file for AArch64 with the functions of the theorems
  that go from the raw text to expanded assembly.

    aarch64-source (linux|apple) FILE.c        (from the project root)

  Prints what the theorems say that the program prints, and returns its exit
  status. The verdict goes to stderr:
    expanded N   Source.compileWith accepts the text for N bytes of stack
    assembly     only Source.compileAsm accepts it, as nothing bounds the stack
                 or a builtin function has no expansion proof
    calls, expanded N   Source.compileCalls, as calls have more arguments than
    calls, assembly     the function has parameters; or Source.compileCallsAsm
  Status 125 with a reason means that the text is refused. The external
  functions are those of `console`. The checked preprocessor gets the
  headers of tests/preprocess/include and of CCOMP_INCLUDE; gcc provides the
  transcript that it checks.
-/
import LCC.AArch64.Integration.SourceText
import LCC.Driver.Preprocess

namespace LCC.AArch64.SourceTest
open LCC.AArch64.Integration LCC.Cparser

def budget : Nat := 1000000

inductive Verdict where
  | refused (why : String)
  | accepted (what : String) (r : Int32) (t : Trace)

/-- The functions of the theorems; the reasons come from their parts. -/
def verdict (abi : Archi.AbiKind) (flags : Clflags) (env : Preprocess.Env)
    (name source candidate : String) : Verdict :=
  letI : ABI := ⟨abi⟩
  let opts : FrontendHook.Options := { flags }
  let X := console.model
  let size (s : Pipeline.Source) := (Pipeline.stackSize (pipeline opts []) s).toOption.getD 0
  match Source.compileAsm X opts [] budget env name source candidate with
  | some (c, _, r, t) =>
    let N := size (Pipeline.source c.tr)
    match Source.compileWith X opts [] budget N env name source candidate with
    | some (_, _, r, t) => .accepted s!"expanded {N}" r t
    | none => .accepted "assembly" r t
  | none =>
  match Source.compileCallsAsm X opts [] budget env name source candidate with
  | some (c, _, r, t) =>
    let N := size (wideSource c.tr)
    match Source.compileCalls X opts [] budget N env name source candidate with
    | some (_, _, r, t) => .accepted s!"calls, expanded {N}" r t
    | none => .accepted "calls, assembly" r t
  | none => .refused <| match Preprocess.validate env source candidate with
    | none => "preprocessor"
    | some text => match Parse.parse_string name text with
      | .error _ => "syntax"
      | .ok ast => match capture opts name candidate with
        | none => "front end"
        | some c =>
          if !(Source.linked X).validate ast c.typed then "Elab: outside of the fragment"
          else match (Source.linked X).run budget c.typed with
            | none => "undefined, or a function without a model"
            | some _ =>
              if !objectPasses opts name c then "C-to-C passes"
              else match Integration.compileAsm opts [] name c with
                | none => "C2C"
                | some _ => "source evaluation"

def printed (t : Trace) : ByteArray :=
  (Cparser.CSemantics.Objects.Console.printed t).foldl (fun a n => a.push (.ofNat n)) .empty

def main (args : List String) : IO UInt32 := do
  let [target, path] := args | throw (.userError "usage: aarch64-source (linux|apple) FILE.c")
  let (abi, wchar) ← match target with
    | "linux" => pure (Archi.AbiKind.AAPCS64, "unsigned")
    | "apple" => pure (Archi.AbiKind.Apple, "int")
    | _ => throw (.userError s!"unknown ABI {target}")
  let runtime := (← IO.getEnv "CCOMP_INCLUDE").getD "../runtime/include"
  let fixtures := "tests/preprocess/include"
  let headers ← [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures),
      ("stdlib.h", fixtures)].mapM fun (name, dir) => do
    return ("<" ++ name ++ ">", ← IO.FS.readFile (dir ++ "/" ++ name))
  let env : Preprocess.Env :=
    { headers, predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1),
        ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1)]
      aliases := [("__COMPCERT_WCHAR_TYPE__", wchar)] }
  let flags : Clflags :=
    { use_standard_headers := false, option_std := "c11", option_fstruct_passing := true
      prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime].reverse }
  let command := (LCC.Frontend.preprocess_command LCC.Configuration.defaultConfig flags path).map fun a =>
    if a.startsWith "-D__COMPCERT_WCHAR_TYPE__=" then "-D__COMPCERT_WCHAR_TYPE__=" ++ wchar else a
  let cmd :: args := command | throw (.userError "empty preprocessing command")
  let candidate := (← IO.Process.output { cmd, args := args.toArray }).stdout
  match verdict abi flags env path (← IO.FS.readFile path) candidate with
  | .refused why =>
    IO.eprintln s!"refused: {why}"
    return 125
  | .accepted what r t =>
    (← IO.getStdout).write (printed t)
    IO.eprintln what
    return r.toNat.toUInt32 % 256

end LCC.AArch64.SourceTest

def main := LCC.AArch64.SourceTest.main
