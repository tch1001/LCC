/-
  Raw C files against linked images, for check-image.sh. The arguments are
  the include directory of the runtime and pairs of a C file and an image.
  `compileImage` is the function of the theorem about the raw text and the
  machine code. It runs neither the image nor the C file. With `-damage` the
  images have a changed byte in a function and must be refused.
-/
import LCC.Driver.Integration.ObjectImage
import LCC.Driver.Preprocess

#print axioms LCC.Integration.Source.compileImage_correct
#print axioms LCC.Integration.Source.compileImage_inhabited
#print axioms LCC.Integration.Source.compileConsoleImage_correct

open LCC LCC.Integration

def shown (t : Trace) : String :=
  String.ofList ((Cparser.CSemantics.Objects.Console.printed t).map Char.ofNat)

def pairs : List String → List (String × String)
  | a :: b :: r => (a, b) :: pairs r
  | _ => []

def main : List String → IO Unit
  | runtime :: args => do
    let damage := args.head? == some "-damage"
    let fixtures := "tests/preprocess/include"
    let headers ← [("stdarg.h", runtime), ("stddef.h", runtime), ("stdio.h", fixtures),
        ("stdlib.h", fixtures)].mapM fun (name, dir) => do
      return ("<" ++ name ++ ">", ← IO.FS.readFile (dir ++ "/" ++ name))
    let env : Cparser.Preprocess.Env :=
      { headers, predefined := [("__STDC__", 1), ("__STDC_HOSTED__", 1),
          ("__STDC_VERSION__", 201112), ("__COMPCERT__", 1)]
        aliases := [("__COMPCERT_WCHAR_TYPE__", "int")] }
    for (path, image) in pairs (args.filter (· != "-damage")) do
      let source ← IO.FS.readFile path
      let flags : Clflags :=
        { use_standard_headers := false, option_std := "c11"
          prepro_options := ["-nostdinc", "-I" ++ fixtures, "-I" ++ runtime].reverse
          option_fstruct_passing := source.startsWith "// FLAGS: -fstruct-passing\n" }
      let cmd :: gcc := Frontend.preprocess_command Configuration.defaultConfig flags path
        | throw (IO.userError "empty preprocessing command")
      let candidate := (← IO.Process.output {cmd, args := gcc.toArray}).stdout
      let exe ← IO.FS.readBinFile image
      let check (exe : ByteArray) := Source.compileImage console { flags }
        256 200000 env path source candidate exe flags.option_fstruct_passing
      match check exe with
      | none => IO.println s!"{path} {image} refused"
      | some (i, r, t, _) =>
        if damage then
          -- The start of main, found by its symbol.
          let some (s, g) := (i.at 2 i.program.prog_main).map (·.val)
            | throw (IO.userError s!"{image}: no main")
          let some place := (List.range exe.size).find? fun k =>
              (exe.extract k (k + s.size)).toList.map UInt8.toNat == g.bytes exe s.addr s.size
            | throw (IO.userError s!"{image}: no code")
          for k in [place, place + s.size / 2, place + s.size - 1] do
            let bad := exe.set! k (exe[k]! ^^^ 1)
            if (check bad).isSome then throw (IO.userError s!"{image}: accepted with a changed byte at {k}")
          IO.println s!"{path} {image} refused with changed bytes"
        else IO.println s!"{path} {image} {r.toNat % 256} {(shown t).quote}"
  | [] => throw (IO.userError "no runtime directory")
