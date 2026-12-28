/- What `Loaded` of LCC/X86/Binary/Calls/Loader.lean says of the memory of
   a file at a load bias, byte by byte, for tests/binary-loaded.sh. For every
   PT_LOAD segment this prints one line `segment ADDRESS SIZE FLAGS` and one
   line with two hexadecimal digits per byte, or `--` where a relocation of
   another type than R_X86_64_RELATIVE leaves the byte open. The values are
   `Loaded.expected`, which `Loaded.expects` and `Loaded.of_expected` prove to
   be exactly what `Loaded` says of a settled address.
   usage: BinaryLoaded IMAGE BIAS       compiled with tests/lean-native.sh -/
import LCC.X86.Binary.Calls.Loader

open LCC.Binary LCC.Binary.Calls

def hex (n : Nat) : String :=
  String.ofList (Nat.toDigits 16 (n / 16 % 16) ++ Nat.toDigits 16 (n % 16))

def main : List String → IO UInt32
  | [path,bias] => do
    let exe ← IO.FS.readBinFile path
    let bias := bias.toNat!
    for g in segments exe do
      IO.println s!"segment {g.addr} {g.size} {g.flags}"
      let mut line := ""
      for i in [0:g.size] do
        line := line ++ match Loaded.expected exe bias g (g.addr + i) with
          | some x => hex x
          | none => "--"
      IO.println line
    return 0
  | _ => do
    IO.eprintln "usage: BinaryLoaded IMAGE BIAS"
    return 2
