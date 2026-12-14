#!/usr/bin/env bash
# Audit default configuration only. Never evaluate directives as shell code.
# Build lcc and LCC.X86.Binary.Check first. The programs are not executed.
set -euo pipefail
case "${1:-}" in
  ""|--source|--breakdown) ;;
  *) echo "usage: tests/binary-corpus.sh [--source|--breakdown]" >&2; exit 2 ;;
esac
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for source in tests/c/*.c; do
  if grep -q '^// FLAGS:' "$source"; then
    echo "skipped nondefault $source" >&2
    continue
  fi
  path="$work/${source##*/}"
  "$lcc" -stdlib "$runtime" -E "$source" > "$path.i"
  "$lcc" -stdlib "$runtime" -c "$path.i" -o "$path.o"
  "$lcc" -stdlib "$runtime" -pie "$path.o" -o "$path.exe"
done
if [[ "${1:-}" == "--breakdown" ]]; then
  # Keep the evidence budget fixed. The interpreter needs a larger host
  # stack to execute deep register-map chains in unaccepted programs.
  ulimit -s 262144
  lake env lean --tstack=262144 --run tests/integration/CandidateBreakdown.lean "$work"/*.i
  exit 0
fi
lake env lean --run tests/BinaryCorpus.lean "$work"/*.i
if [[ "${1:-}" == "--source" ]]; then
  lake env lean --run tests/integration/CandidateCorpus.lean "$work"/*.i
  lake env lean --run tests/integration/LoopCandidate.lean "$work"/0[1-4]_*.i
fi
