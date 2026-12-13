#!/usr/bin/env python3
"""Link the x86-64 runtime twice and kernel-check the candidate byte slices.

This exercises the validator on the host's archive. The external linker and
section/symbol extraction in this regression are outside the Lean proof.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def output(*args):
    return subprocess.check_output(args, text=True).splitlines()


def fixture(folder, archive, rodata, lean):
    elf = folder / f"fixture-{rodata}"
    subprocess.run(["ld", "--whole-archive", archive, "--no-whole-archive",
                    "-e", "__compcert_i64_utod", "-Ttext=0x400000",
                    f"--section-start=.rodata={rodata:#x}", "-o", elf], check=True)
    binary = elf.read_bytes()
    sections = {}
    for line in output("objdump", "-h", elf):
        fields = line.split()
        if len(fields) >= 6 and fields[1] in (".text", ".rodata"):
            size, base, _, offset = [int(x, 16) for x in fields[2:6]]
            data = binary[offset:offset+size]
            if len(data) != size:
                raise ValueError("incomplete section")
            sections[fields[1]] = (base, data)
    syms = {}
    for line in output("nm", "-S", elf):
        fields = line.split()
        if len(fields) == 4 and fields[2] == "T":
            syms[fields[3]] = int(fields[0], 16), int(fields[1], 16)
    text_base, text = sections[".text"]
    data_base, data = sections[".rodata"]
    print(f"namespace Placement{rodata}", file=lean)
    print(f"def rodata : List Nat := {list(data)}", file=lean)
    print(f"def read8 (p : Int) : List Nat := if p < {data_base} then [] else "
          f"(rodata.drop (p - {data_base}).toNat).take 8", file=lean)
    def sliced(name):
        base, size = syms["__compcert_" + name]
        start = base - text_base
        if start < 0 or start + size > len(text):
            raise ValueError("invalid symbol range")
        return base, list(text[start:start+size])

    for kind in ("utod", "utof", "dtou"):
        base, code = sliced("i64_" + kind)
        print(f"def leaf_{kind} : Image := ⟨{base}, {code}, read8⟩", file=lean)
        print(f"example : check .{kind} leaf_{kind} = true := by decide +kernel", file=lean)
        # Damage a branch displacement. Validation checks even untaken paths.
        at = 9 if kind == "dtou" else 4
        code[at] ^= 1
        print(f"example : check .{kind} ⟨{base}, {code}, read8⟩ = false := by decide +kernel",
              file=lean)
    print("example : check .dtou {leaf_dtou with read8 := fun _ => []} = false "
          ":= by decide +kernel", file=lean)
    print("example : check .dtou {leaf_dtou with read8 := fun _ => List.replicate 8 0} "
          "= false := by decide +kernel", file=lean)
    # Include the int64 target before the signed backward composite jump.
    for kind, at in (("int64", 6), ("int32", 6), ("float64", 10), ("composite", 1)):
        base, code = sliced("va_" + kind)
        print(f"def va_{kind} : Image := ⟨{base}, {code}, read8⟩", file=lean)
        print(f"example : Vararg.checkFetch .{kind} va_{kind} va_int64 = true "
              ":= by decide +kernel", file=lean)
        code[at] ^= 1
        print(f"example : Vararg.checkFetch .{kind} ⟨{base}, {code}, read8⟩ va_int64 = false "
              ":= by decide +kernel", file=lean)
    base, code = sliced("va_saveregs")
    print(f"def va_save : Image := ⟨{base}, {code}, read8⟩", file=lean)
    print("example : Vararg.checkSave va_save = true := by decide +kernel", file=lean)
    print("""
private def nestedCall (off : Int) : Option Bool := do
  let (m,b) := Mem.alloc Mem.empty 0 208
  let sp := Val.Vptr b (POfs.repr off)
  let r : Asm.regset := fun
    | .PC => .Vptr b POfs.zero
    | .IR .RSP | .IR .R10 => sp
    | .IR .RDI => .Vlong I64.one
    | .IR .RAX => .Vint I32.one
    | .FR .XMM7 => .Vfloat Float.zero
    | _ => .Vundef
  let (rs,m') ← Vararg.callSave va_save r m
  let ra ← Mem.loadv .Mint64 m' (Vararg.plus sp (-8))
  let gp ← Mem.loadv .Mint64 m' sp
  let fp ← Mem.loadv .Mfloat64 m' (Vararg.plus sp 160)
  return ra == .Vptr b POfs.one && rs .PC == ra && rs (.IR .RSP) == sp &&
    gp == .Vlong I64.one && fp == .Vfloat Float.zero

#guard nestedCall 16 = some true
#guard (nestedCall 0).isNone
#guard (nestedCall 8).isNone

private instance : Asmexpandaux.InternStringOracle := ⟨fun _ => Pos.xH⟩

private def frameCall (start : Int) : Option Bool := do
  let (m,b) := Mem.alloc Mem.empty 0 256
  let sp := Val.Vptr b (POfs.repr start)
  let r : Asm.regset := fun
    | .PC => .Vptr b POfs.zero
    | .IR .RSP => Vararg.plus sp 200
    | .IR .RDI => .Vlong I64.one
    | .IR .RAX => .Vint I32.one
    | .FR .XMM7 => .Vfloat Float.zero
    | _ => .Vundef
  let out := Vararg.runFrame va_save (Genv.empty_genv [])
    Asmexpandaux.dummy_function r m (Vararg.prologue 16 POfs.zero)
  let (rs,m') ← match out with
    | .Stuck => none
    | .Next regs mem => some (regs,mem)
  let link ← Mem.loadv .Mint64 m' sp
  let gp ← Mem.loadv .Mint64 m' (Vararg.plus sp 16)
  let fp ← Mem.loadv .Mfloat64 m' (Vararg.plus sp 176)
  return link == Vararg.plus sp 208 && rs (.IR .RAX) == link &&
    rs (.IR .RSP) == sp && gp == .Vlong I64.one && fp == .Vfloat Float.zero

#guard frameCall 16 = some true
#guard (frameCall 0).isNone
#guard (frameCall 8).isNone
""", file=lean)
    # Redirect the last SIMD save to the wrong slot.
    code[-5] ^= 16
    print(f"example : Vararg.checkSave ⟨{base}, {code}, read8⟩ = false "
          ":= by decide +kernel", file=lean)
    print(f"end Placement{rodata}", file=lean)


def main():
    archive = Path(os.environ.get("RUNTIME", "../runtime")) / "libcompcert.a"
    with TemporaryDirectory(dir=".lake") as tmp:
        path = Path(tmp) / "RuntimeLinked.lean"
        with path.open("w") as lean:
            print("import LCC.Runtime.SaveFrame\nopen LCC LCC.Runtime.X86", file=lean)
            for address in (0x410000, 0x3f0000):
                fixture(path.parent, archive, address, lean)
        subprocess.run(["lake", "env", "lean", path], check=True)
    print("Validated 16 linked runtime leaves and rejected 20 damaged candidates.")


if __name__ == "__main__":
    main()
