"""Exercise actual raw C output on all nine PowerPC configurations."""
from pathlib import Path
import runpy
import subprocess
import tempfile

import unicorn
from unicorn import ppc_const as ppc


def main():
    execute = runpy.run_path("tests/powerpc-execute.py")["execute"]
    cpus = [
        ("ppc", unicorn.UC_MODE_PPC32, None),
        ("ppc64", unicorn.UC_MODE_PPC64, ppc.UC_CPU_PPC64_970_V2_2),
        ("e5500", unicorn.UC_MODE_PPC64, ppc.UC_CPU_PPC64_E5500),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "main.c"
        src.write_text("#define K 12\nint main(void){return (K - 5) * 6;}\n")
        cmd = ["lean", "--run", "tools/PowerPCSource.lean"]
        for arch, mode, model in cpus:
            for system in ["linux", "eabi", "eabi-diab"]:
                target = f"{arch}-{system}"
                image = subprocess.check_output([*cmd, target, str(src)])
                for seed in [0, 0xbaadfeed, 0xffffffff]:
                    regs = [(seed + i * 0x1234567) & 0xffffffff for i in range(32)]
                    out = execute(mode, model, image, regs)
                    assert out[3] == 42, (target, out[3])
        for target, status, body in [
            ("rv64-linux", 2, b"return 42;"),
            ("ppc-linux", 1, b"return 1/0;"),
            ("e5500-linux", 1, b"return sizeof(void*);"),
            ("ppc64-eabi", 1, b"return 4; /*\xc0\x80*/"),
        ]:
            src.write_bytes(b"int main(void){" + body + b"}\n")
            bad = subprocess.run([*cmd, target, str(src)], capture_output=True)
            assert bad.returncode == status and not bad.stdout and bad.stderr, (target, bad)
        print("Raw C PowerPC bytes returned 42 in 27 emulations across nine targets, four rejections passed")


if __name__ == "__main__":
    main()
