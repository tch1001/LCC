"""Native regressions for driver mode selection and host process exits.

Run after building lcc. Each compiler invocation uses an isolated configuration
and the same GNU x86-64 tools that the driver normally launches.
"""

import itertools
import os
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
COMPILER = Path(os.environ.get("LCC", ROOT / ".lake/build/bin/lcc")).resolve()
STAGES = ["preprocessor", "assembler", "linker"]


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(work, *args, profile=False, failure=None):
    env = os.environ.copy()
    env.pop("COMPCERT_CONFIG", None)
    env["LCC_PROFILE_PASSES"] = str(int(profile))
    env["LCC_TEST_STOP"] = failure or ""
    (work / "calls").write_text("")
    result = subprocess.run(
        [COMPILER, "-conf", "tools.ini", *args],
        cwd=work, env=env, timeout=30, capture_output=True, text=True,
    )
    check(result.returncode == (2 if failure else 0),
          f"unexpected exit {result.returncode} for {args[:8]}\n{result.stderr}")
    if failure:
        check(f"{failure} command failed with exit code 27" in result.stderr, result.stderr)
    return (work / "calls").read_text().splitlines(), result


def configure(work):
    for stage in STAGES:
        wrapper = work / stage
        wrapper.write_text("""#!/usr/bin/env python3
import os, sys
from pathlib import Path
stage = Path(sys.argv[0]).name
args = sys.argv[1:]
with open("calls", "a") as log:
    mode = "response" if len(args) == 1 and args[0].startswith("@") else "direct"
    print(stage, mode, file=log)
if os.environ.get("LCC_TEST_STOP") == stage:
    sys.exit(27)
os.execvp("gcc", ["gcc", *args])
""")
        wrapper.chmod(0o700)
    (work / "tools.ini").write_text(f"""prepro={work / 'preprocessor'}
asm={work / 'assembler'}
linker={work / 'linker'}
prepro_options=-m64 -U__GNUC__ -U__SIZEOF_INT128__ -E
asm_options=-m64 -c
linker_options=-m64
arch=x86
model=64
abi=standard
endianness=little
system=linux
has_runtime_lib=false
has_standard_headers=false
asm_supports_cfi=true
response_file_style=gnu
pic_supported=true
""")
    (work / "unit.c").write_text("""#pragma reserve_register rbx
volatile int seed = 5;
int twice(int x) { return x * 2; }
int main(void) { return twice(seed) != 10; }
""")


def check_modes(work):
    dumps = ["-dclight", "-dcminor", "-drtl", "-dltl", "-dmach"]
    suffixes = ["s", "light.c", "cm", "ltl", "mach", *(f"rtl.{i}" for i in range(9))]
    for flags in [["-O0"], ["-O3", "-g"]]:
        reference = None
        for timed, profile, traced in itertools.product([False, True], repeat=3):
            modes = (["-timings"] if timed else []) + (["-dalloctrace"] if traced else [])
            for ext in [*suffixes, "alloctrace"]:
                (work / f"unit.{ext}").unlink(missing_ok=True)
            calls, result = run(work, *flags, *modes, *dumps, "-S", "unit.c", profile=profile)
            check(calls == ["preprocessor direct"], calls)
            check(("Total compilation time" in result.stdout) == timed, result.stdout)
            check(("[profile] start Clight generation" in result.stderr) == profile, result.stderr)
            check((work / "unit.alloctrace").exists() == traced, modes)
            current = {}
            for ext in suffixes:
                data = (work / f"unit.{ext}").read_bytes()
                if ext == "s":
                    data = b"".join(line for line in data.splitlines(keepends=True)
                                    if not line.startswith(b"# Command line:"))
                check(data, f"empty {ext} output")
                current[ext] = data
            if reference is None:
                reference = current
            for ext, data in current.items():
                check(data == reference[ext], f"changed {ext} under {flags}, {modes}, {profile}")


def check_tools(work):
    direct = [f"{stage} direct" for stage in STAGES]
    for i, stage in enumerate(STAGES):
        calls, _ = run(work, "unit.c", "-o", "example", failure=stage)
        check(calls == direct[:i + 1], f"continued after {stage} error: {calls}")
    long_flags = [f"-DPIPELINE_ARG_{i}=1" for i in range(440)]
    calls, _ = run(work, *long_flags, "unit.c", "-o", "example")
    check(calls == ["preprocessor response", *direct[1:]], calls)
    subprocess.run([work / "example"], check=True, timeout=10)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="pipeline-", dir=ROOT / ".lake/build") as directory:
        workspace = Path(directory)
        configure(workspace)
        check_modes(workspace)
        check_tools(workspace)
    print("16 instrumentation combinations, 3 fail-fast paths and GNU response-file link passed")
