import LCC.Driver.Integration.FileIO

open LCC LCC.Integration

#print axioms Execution.parsed
#print axioms compile_derivation
#print axioms compileUnit_iff
#print axioms checkFiles_iff
#print axioms checkFiles_sound
#print axioms checkLeaf_sound
#print axioms checkLeaf_runs
#print axioms compileCFile_emits
#print axioms compileCFile_leaf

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
  let some o := checkLeaf {} 128 env "main.c" source obj exe
    | throw (IO.userError "rejected the assembled and linked files")
  unless o.result == 42 do throw (IO.userError "wrong result")
  let some a := Binary.Elf.lookup obj false true "main" | throw (IO.userError "missing object main")
  let some b := Binary.Elf.lookup exe true true "main" | throw (IO.userError "missing image main")
  let bias := 0x100000
  let stack := 0xffff0008
  let caller := 0x418000
  let mem := Binary.Machine.image exe b bias stack caller
  let some last := Binary.Machine.run 6 ⟨bias + b.addr, stack, 17, mem⟩
    | throw (IO.userError "execution from image failed")
  unless last.rax == o.result.toNat && last.rip == caller && last.rsp == stack + 8 do
    throw (IO.userError "image result mismatch")
  if PrintAsmProof.check (o.printer {}) o.program (o.assembly {} ++ "nop\n") then
    throw (IO.userError "accepted modified assembly")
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
