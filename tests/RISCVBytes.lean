/- Write a raw, uncompressed standalone main or dump per-function fields
   for differential testing. No ELF sections or relocation records. -/
import LCC.RISCV.EncodeInteger
open LCC LCC.RISCV

private def batch (t : Model) (path source : String) : Option String := do
  let defs ← (Cparser.Parse.parse_preprocessed_text path source).toOption
  let mut out := ""
  for decl in defs do
    let (name, code) ← match IntegerC.lowerFunction t decl, SplitLong.lowerFunction t decl with
      | some (name, fn), _ => (compileLeaf t fn).map (name, ·)
      | _, some (name, fn) => (SplitLong.compileFunction fn).map (name, ·)
      | _, _ => none
    let bytes ← Encoding.encodeBlock t code
    out := out ++ name ++ " " ++ String.intercalate " " (bytes.map (fun b => toString b.toNat)) ++ "\n"
  return out

def main (args : List String) : IO UInt32 := do
  let [arch, path, dest] := args
    | IO.eprintln "expected rv32|rv64 input.i output.bin|--dump"; return 2
  let model ← match arch with
    | "rv32" => pure Model.rv32
    | "rv64" => pure Model.rv64
    | _ => IO.eprintln "expected rv32 or rv64"; return 2
  let source ← IO.FS.readFile path
  if dest == "--dump" then
    let some fields := batch model path source | IO.eprintln "unsupported function"; return 2
    IO.print fields
  else
    let some bytes := Encoding.checkedBytes model path source
      | IO.eprintln "unsupported or stuck main"; return 2
    IO.FS.writeBinFile dest (ByteArray.mk (bytes.toArray.map (fun b => b.toNat.toUInt8)))
  return 0
