"""Compare raw-source listings with Clang using the RISC-V ABI harness."""
from pathlib import Path
import runpy
import subprocess
import tempfile


def main():
    harness = runpy.run_path("tests/riscv-leaf.py")
    build = harness["build"]
    machine = harness["Machine"]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = work / "main.c"
        asm = work / "main.s"
        for bits in [32, 64]:
            command = ["lean", "--run", "tools/CheckSource.lean", "riscv", f"riscv{bits}-linux", str(src)]
            src.write_text("#define K 40\nint main(void){return -((K * 2 - 39) + (K > 0));}\n")
            generated = subprocess.run(command, capture_output=True, text=True, check=True)
            asm.write_text(generated.stdout)
            for compressed in [False, True]:
                for path, name in [(asm, "lcc"), (src, "clang")]:
                    exe = work / name
                    build(bits, path, exe, compressed, "main")
                    value = machine(bits, exe, compressed).call("main", [])
                    assert value == (1 << bits) - 42, (bits, name, compressed, hex(value))
            src.write_text("int main(void){return sizeof(long);}\n")
            bad = subprocess.run(command, capture_output=True, text=True)
            assert bad.returncode == 1 and not bad.stdout and "supported" in bad.stderr
            print(f"RV{bits} raw C listings returned -42 with and without C extension, matching Clang")


if __name__ == "__main__":
    main()
