#!/usr/bin/env bash
# Integration checks relative to the immutable x86-64 feature parity checkpoint.
# Usage: COMPCERT_ROOT=/path/to/compcert tools/check-post-parity.sh [--proofs]
# Use a PCRE2-enabled rg. On the shared host, prefix with ../lean-job.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
base=4813629890e7d1c20dbf51626508589c35d21c35
case "${1:-}" in
  "") proofs_only=0 ;;
  --proofs) proofs_only=1 ;;
  *) echo 'usage: tools/check-post-parity.sh [--proofs]' >&2; exit 2 ;;
esac

# Query Git into a file. A failed inventory command must fail this script,
# including in a worktree with untracked proof files or a pending merge.
mkdir -p .lake
work=$(mktemp -d .lake/post-parity.XXXXXX)
trap 'rm -rf "$work"' EXIT
git merge-base --is-ancestor "$base" HEAD
git diff --name-only --diff-filter=ACMR -z "$base" -- '*.lean' > "$work/files"
git ls-files -z --others --exclude-standard -- '*.lean' >> "$work/files"
sources=()
modules=()
entry=()
export_entry=()
tests=()
while IFS= read -r -d '' path; do
  if [[ -L "$path" || ! -f "$path" ]]; then
    printf 'unexpected Lean source: %s\n' "$path" >&2
    exit 1
  fi
  case "$path" in
    LCC/Driver/EntryProof.lean|LCC/Driver/Integration/Command.lean)
      # These proofs import the real executable main. Importing them into LCC
      # would export a conflicting main declaration to all library clients.
      sources+=("$path")
      mod=${path%.lean}
      entry+=("${mod//\//.}")
      ;;
    LCC/Driver/Integration/Clightgen.lean)
      sources+=("$path")
      export_entry+=(LCC.Driver.Integration.Clightgen)
      ;;
    LCC.lean|LCC/*.lean)
      sources+=("$path")
      mod=${path%.lean}
      modules+=("${mod//\//.}")
      ;;
    LCCMain.lean|ClightgenMain.lean)
      sources+=("$path")
      ;;
    AArch64Main.lean|ARMMain.lean)
      # The roots of lcc-aarch64 and lcc-arm. They are scanned like the other
      # sources and their executables are built below.
      sources+=("$path")
      ;;
    tests/integration/Axioms.lean) ;;
    tests/*.lean) tests+=("$path") ;;
    tools/arm_upper/*.lean)
      # Pieces of proof text that tools/specialise_arm_upper.py puts into the
      # generated modules under LCC/ARM/Upper. They are not modules, so they
      # are scanned here and checked where the generated modules are built.
      sources+=("$path")
      ;;
    tools/*.lean) tests+=("$path"); sources+=("$path") ;;
    *) printf 'unclassified Lean file: %s\n' "$path" >&2; exit 1 ;;
  esac
done < "$work/files"
(( ${#modules[@]} > 0 && ${#tests[@]} > 0 ))
printf 'Explicitly building %s changed library modules\n' "${#modules[@]}"
lake build "${modules[@]}" "${entry[@]}" "${export_entry[@]}" LCC LCCMain ClightgenMain lcc clightgen \
  lcc-aarch64 lcc-arm
bash tools/check-proof-boundary.sh --extra-sources "${sources[@]}"
TMPDIR="$PWD/$work" bash tests/proof-boundary-selftest.sh
LCC_AUDIT_MODULES="LCC.Cparser.Parser ${modules[*]}" \
  lake env lean -DwarningAsError=true tests/integration/Axioms.lean

# The two executables define different 'main' declarations. Audit each
# separately so neither can mask missing library imports in the root check.
for executable in LCCMain ClightgenMain; do
  audit=("$executable")
  if [[ "$executable" = LCCMain ]]; then
    audit+=("${entry[@]}")
  else
    audit+=("${export_entry[@]}")
  fi
  {
    for name in "${audit[@]}"; do printf 'import %s\n' "$name"; done
    cat tests/integration/Axioms.lean
  } > "$work/Executable.lean"
  LCC_AUDIT_MODULES="${audit[*]}" lake env lean -DwarningAsError=true "$work/Executable.lean"
done

# Start Lake once to set up the Lean path. Still run each test in its own
# process to catch namespace issues, duplicate entry points and missing imports.
lake env bash -euc '
  for path; do
    printf "Testing %s\n" "$path"
    lean "$path"
  done
' bash "${tests[@]}"
printf 'Lean test files passed: %s\n' "${#tests[@]}"
(( proofs_only )) && exit 0

export COMPCERT_ROOT="${COMPCERT_ROOT:-$(cd .. && pwd)}"
export CCOMP="${CCOMP:-$COMPCERT_ROOT/ccomp}"
export RUNTIME="${RUNTIME:-$COMPCERT_ROOT/runtime}"
export COMPCERT_CONFIG="${COMPCERT_CONFIG:-$COMPCERT_ROOT/compcert.ini}"
export LCC="$PWD/.lake/build/bin/lcc" TEST_DIR="$PWD/tests/c"
bash tests/run.sh | tee "$work/corpus"
# run.sh permits a few classified assembly differences. Before introducing
# optimisations, require full parity with the original 84-program corpus.
grep -Eq '^assembly byte-identical: +84 +differing: 0$' "$work/corpus"
grep -Eq '^run matches \(status \+ stdout\): +84 +differing: 0$' "$work/corpus"
bash tests/negative-corpus.sh
bash tests/binary-check.sh
bash tests/binary-corpus.sh --source
bash tests/binary-loop.sh
bash tests/loop-trace.sh
lake env lean --run tests/TransformLoopDriverProof.lean tests/c/0[1-4]_*.c
lake env lean --run tests/TransformScopedLoops.lean tests/c/0[1-4]_*.c
lake env lean --run tests/AsmexpandPrograms.lean
bash tests/target-selection.sh
lake env lean --run tests/PreprocessGcc.lean
CCOMP_INCLUDE="$RUNTIME/include" lake env lean --run tests/PreprocessCorpus.lean --frontend
bash tests/preprocess-checked.sh
bash tests/integration/artifacts.sh
bash tests/integration/check-source.sh
bash tests/integration/check-loops.sh
bash tests/driver-cli.sh
bash tests/pipeline-smoke.sh
python3 -B tests/pipeline-modes.py
bash tests/lexer-smoke.sh
bash tests/parser-errors-smoke.sh
python3 -B tests/runtime-linked.py
python3 -B tests/benchmarks/test_runtime.py
python3 -B tests/benchmarks/test_results.py
bash tests/x86_32-native.sh
bash tests/x86-platforms.sh
bash tests/x86-win64.sh
bash tests/x86-scalar.sh
bash tests/x86-checked-main.sh --source
python3 -B tests/aarch64-constants.py
PYTHONDONTWRITEBYTECODE=1 LEAN_JOB= bash tests/arm-smoke.sh
lake env python3 -B tests/riscv-leaf.py
lake env python3 -B tests/integration/riscv.py
ppc=()
if command -v qemu-ppc >/dev/null && command -v qemu-ppc64 >/dev/null; then
  ppc+=(--qemu)
else
  echo 'QEMU PowerPC unavailable. Skipping execution of native PowerPC64 long vectors.'
fi
PYTHONDONTWRITEBYTECODE=1 bash tests/powerpc.sh "${ppc[@]}"
lake env python3 -B tests/integration/powerpc.py
lake env lean --run tests/PrintAsmCorpus.lean "$RUNTIME" tests/c/*.c
