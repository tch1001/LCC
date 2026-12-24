/-
  Compiles an unedited C file for AArch64 with the functions of the theorems
  that go from the raw text to expanded assembly.

    aarch64-source (linux|apple) FILE.c [FLAG ...] [--image OUT]

  Run it from the project root.

  The flags are -DNAME=VALUE, -funstructured-switch and -fpacked-structs;
  -fstruct-passing and -std=c11 are on.

  Prints what the theorems say that the program prints, and returns its exit
  status. The verdict goes to stderr:
    process N    Source.compileProcess accepts the text for N bytes of stack: it
                 calls nothing but putchar, and the verified loader accepts the
                 program; with --image OUT the first state goes to OUT and its
                 memory to OUT.bin, for tests/aarch64-process.py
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
import LCC.AArch64.Integration.SourceProcess
import LCC.Driver.Preprocess

namespace LCC.AArch64.SourceTest
open LCC.AArch64.Integration LCC.Cparser

def budget : Nat := 1000000

/-- The address of the image. -/
def base : Nat := 0x400000

/-- An accepted text comes with the equation that the theorem needs. -/
inductive Verdict [ABI] (opts : FrontendHook.Options)
    (env : Preprocess.Env) (name source candidate : String) where
  | refused (why : String)
  /-- `Source.compileProcess_correct` applies. -/
  | process (N : Nat) (c : Capture) (q : Asm.Program) (i : Machine.Loading) (r : Int32) (t : Trace)
      (_ : Source.compileProcess opts [] budget N base env name source candidate = some (c, (q, i), r, t))
  /-- `Source.compileWith_correct` applies. -/
  | expanded (N : Int) (c : Capture) (q : Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileWith console.model opts [] budget N env name source candidate = some (c, q, r, t))
  /-- `Source.compileCalls_correct` applies. -/
  | calls (N : Int) (c : Capture) (q : Asm.Program × Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileCalls console.model opts [] budget N env name source candidate = some (c, q, r, t))
  /-- `Source.compileAsm_correct` applies. -/
  | assembly (c : Capture) (q : Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileAsm console.model opts [] budget env name source candidate = some (c, q, r, t))
  /-- `Source.compileCallsAsm_correct` applies. -/
  | callsAssembly (c : Capture) (q : Asm.Program × Asm.Program) (r : Int32) (t : Trace)
      (_ : Source.compileCallsAsm console.model opts [] budget env name source candidate = some (c, q, r, t))

/-- The text is evaluated once for all four functions. -/
def verdict [ABI] (opts : FrontendHook.Options) (env : Preprocess.Env)
    (name source candidate : String) : Verdict opts env name source candidate :=
  let size (s : Pipeline.Source) := (Pipeline.stackSize (pipeline opts []) s).toOption.getD 0
  match h : Source.read (Source.linked console.model) opts budget env name source candidate with
  | some (c, r, t) =>
    let N := size (Pipeline.source c.tr)
    match h' : compileLinked opts [] name c N with
    | some q =>
      match h'' : Source.place N.toNat base q with
      | some i =>
        if hN : (N.toNat : Int) = N then
          .process N.toNat c q i r t (Source.through_iff.mpr ⟨h, by simp [hN, h', h'']⟩)
        else .expanded N c q r t (Source.through_iff.mpr ⟨h, h'⟩)
      | none => .expanded N c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none =>
    match h' : compileAsm opts [] name c with
    | some q => .assembly c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none =>
    let N := size (wideSource c.tr)
    match h' : compileWide (Pipeline.expanded (pipeline opts []) · N) opts name c with
    | some q => .calls N c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none =>
    match h' : compileWide (Pipeline.compile (pipeline opts [])) opts name c with
    | some q => .callsAssembly c q r t (Source.through_iff.mpr ⟨h, h'⟩)
    | none => .refused (if objectPasses opts name c then "C2C" else "C-to-C passes")
  | none => .refused <| match Preprocess.validate env source candidate with
    | none => "preprocessor"
    | some text => match Parse.parse_string name text with
      | .error _ => "syntax"
      | .ok ast => match capture opts name candidate with
        | none => "front end"
        | some c =>
          if (Source.linked console.model).validate ast c.typed
          then "undefined, or a function without a model"
          else "Elab: outside of the fragment"

def printed (t : Trace) : ByteArray :=
  (Cparser.CSemantics.Objects.Console.printed t).foldl (fun a n => a.push (.ofNat n)) .empty

/-- A flag in the options of the compiler and in the initial macros. -/
def flag (env : Preprocess.Env) (flags : Clflags) (f : String) :
    IO (Preprocess.Env × Clflags) := do
  match f with
  | "-fstruct-passing" | "-std=c11" => return (env, flags)
  | "-funstructured-switch" => return (env, { flags with option_funstructured_switch := true })
  | "-fpacked-structs" => return (env, { flags with option_fpacked_structs := true })
  | f =>
    let [name, value] := (f.drop 2).toString.splitOn "=" | throw (.userError s!"unknown flag {f}")
    unless f.startsWith "-D" do throw (.userError s!"unknown flag {f}")
    let env := match value.toNat? with
      | some n => { env with predefined := env.predefined ++ [(name, n)] }
      | none => { env with aliases := env.aliases ++ [(name, value)] }
    return (env, { flags with prepro_options := f :: flags.prepro_options })

/-- The first state of an image, in the format of tests/aarch64-image.py. -/
def writeImage (out : String) (i : Machine.Loading) : IO Unit := do
  let top := i.start.sp.toNat
  let mut bytes := ByteArray.empty
  let mut zeros := 0
  for k in List.range (top - i.lo) do
    let v := (i.start.mem (BitVec.ofNat 64 (i.lo + k))).toNat.toUInt8
    if v = 0 then zeros := zeros + 1 else
      for _ in List.range zeros do bytes := bytes.push 0
      zeros := 0
      bytes := bytes.push v
  IO.FS.writeBinFile (out ++ ".bin") bytes
  IO.FS.writeFile out s!"at {i.lo}\npc {i.start.pc.toNat}\nsp {top}\n"

def main (args : List String) : IO UInt32 := do
  let target :: path :: rest := args
    | throw (.userError "usage: aarch64-source (linux|apple) FILE.c [FLAG ...] [--image OUT]")
  let (rest, image) := match rest.reverse with
    | out :: "--image" :: rest => (rest.reverse, some out)
    | _ => (rest, none)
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
  let (env, flags) ← rest.foldlM (fun (env, flags) f => flag env flags f) (env, flags)
  let command := (LCC.Frontend.preprocess_command LCC.Configuration.defaultConfig flags path).map fun a =>
    if a.startsWith "-D__COMPCERT_WCHAR_TYPE__=" then "-D__COMPCERT_WCHAR_TYPE__=" ++ wchar else a
  let cmd :: args := command | throw (.userError "empty preprocessing command")
  let candidate := (← IO.Process.output { cmd, args := args.toArray }).stdout
  let source ← IO.FS.readFile path
  let _ : ABI := ⟨abi⟩
  let accept (what : String) (r : Int32) (t : Trace) : IO UInt32 := do
    (← IO.getStdout).write (printed t)
    IO.eprintln what
    return r.toNat.toUInt32 % 256
  match verdict { flags } env path source candidate with
  | .refused why =>
    IO.eprintln s!"refused: {why}"
    return 125
  | .process N _ _ i r t _ =>
    if let some out := image then writeImage out i
    accept s!"process {N}" r t
  | .expanded N _ _ r t _ => accept s!"expanded {N}" r t
  | .calls N _ _ r t _ => accept s!"calls, expanded {N}" r t
  | .assembly _ _ r t _ => accept "assembly" r t
  | .callsAssembly _ _ r t _ => accept "calls, assembly" r t

end LCC.AArch64.SourceTest

def main := LCC.AArch64.SourceTest.main
