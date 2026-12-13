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
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git merge-base --is-ancestor "$base" HEAD
git diff --name-only --diff-filter=ACMR -z "$base" -- '*.lean' > "$work/files"
git ls-files -z --others --exclude-standard -- '*.lean' >> "$work/files"
sources=()
modules=()
tests=()
while IFS= read -r -d '' path; do
  if [[ -L "$path" || ! -f "$path" ]]; then
    printf 'unexpected Lean source: %s\n' "$path" >&2
    exit 1
  fi
  case "$path" in
    LCC.lean|LCC/*.lean)
      sources+=("$path")
      mod=${path%.lean}
      modules+=("${mod//\//.}")
      ;;
    LCCMain.lean|ClightgenMain.lean)
      sources+=("$path")
      ;;
    tests/integration/Axioms.lean) ;;
    tests/*.lean) tests+=("$path") ;;
    *) printf 'unclassified Lean file: %s\n' "$path" >&2; exit 1 ;;
  esac
done < "$work/files"
(( ${#modules[@]} > 0 && ${#tests[@]} > 0 ))
printf 'Explicitly building %s changed library modules\n' "${#modules[@]}"
lake build "${modules[@]}" LCC lcc clightgen
bash tools/check-proof-boundary.sh --extra-sources "${sources[@]}"
LCC_AUDIT_MODULES="LCC.Cparser.Parser ${modules[*]}" \
  lake env lean -DwarningAsError=true tests/integration/Axioms.lean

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
bash tests/target-selection.sh
lake env lean --run tests/PreprocessGcc.lean
bash tests/integration/artifacts.sh
bash tests/driver-cli.sh
bash tests/pipeline-smoke.sh
bash tests/lexer-smoke.sh
bash tests/parser-errors-smoke.sh
python3 -B tests/runtime-linked.py
python3 -B tests/benchmarks/test_runtime.py
python3 -B tests/benchmarks/test_results.py
bash tests/powerpc-asm.sh
bash tests/x86_32-native.sh
bash tests/x86-platforms.sh
