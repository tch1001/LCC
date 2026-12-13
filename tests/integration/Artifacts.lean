import LCC.Driver.Integration.Artifacts

open LCC LCC.Integration

#print axioms Execution.parsed
#print axioms compile_derivation
#print axioms compileUnit_iff
#print axioms checkFiles_iff
#print axioms checkFiles_sound

private def source :=
  "#include \"numbers.h\"\n#if FLAG\nint main(void){ int x = N; x = x + 1; return x; }\n#endif\n"
private def env : Cparser.Preprocess.Env :=
  { headers := [("\"numbers.h\"", "#define FLAG 1\n#define N 41\n")] }

private def reject (obj exe : ByteArray) (reason : String) : IO Unit := do
  if (checkFiles {} 128 env "main.c" source obj exe).isSome then
    throw (IO.userError s!"accepted {reason}")

private def damage (b : ByteArray) (off : Nat) : ByteArray :=
  b.set! off (b[off]! + 1)

private def checkPair (obj exe : ByteArray) : IO Unit := do
  let some o := checkFiles {} 128 env "main.c" source obj exe
    | throw (IO.userError "rejected the assembled and linked files")
  unless o.result == 42 do throw (IO.userError "wrong result")
  let some a := Binary.Elf.lookup obj false true "main" | throw (IO.userError "missing object main")
  let some b := Binary.Elf.lookup exe true true "main" | throw (IO.userError "missing image main")
  reject (damage obj (a.off obj)) exe "changed object opcode"
  reject obj (damage exe (b.off exe + b.size - 1)) "changed linked return"
  reject obj (exe.extract 0 64) "truncated executable"
  if (checkFiles {} 128 env "main.c" "int main(void){return 7;}\n" obj exe).isSome then
    throw (IO.userError "accepted files for a different source")
  IO.println s!"Validated object and executable for main returning {o.result.toNat}"

def main (args : List String) : IO Unit := do
  match args with
  | ["emit", path] =>
    let some o := compileUnit {} 128 env "main.c" source
      | throw (IO.userError "checked compilation failed")
    IO.FS.writeFile path (o.assembly {})
  | ["check", path, pie, fixed] =>
    let obj ← IO.FS.readBinFile path
    checkPair obj (← IO.FS.readBinFile pie)
    checkPair obj (← IO.FS.readBinFile fixed)
  | _ => throw (IO.userError "use tests/integration/artifacts.sh")
