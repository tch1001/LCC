#!/usr/bin/env bash
# Audit default configuration only. Never evaluate directives as shell code.
# Build lcc and LCC.X86.Binary.Check first. The programs are not executed.
set -euo pipefail
case "${1:-}" in
  ""|--source) ;;
  *) echo "usage: tests/binary-corpus.sh [--source]" >&2; exit 2 ;;
esac
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for source in tests/c/*.c; do
  if grep -q '^// FLAGS:' "$source"; then
    echo "skipped nondefault $source"
    continue
  fi
  path="$work/${source##*/}"
  "$lcc" -stdlib "$runtime" -E "$source" > "$path.i"
  "$lcc" -stdlib "$runtime" -c "$path.i" -o "$path.o"
  "$lcc" -stdlib "$runtime" -pie "$path.o" -o "$path.exe"
done
lake env lean --run tests/BinaryCorpus.lean "$work"/*.i
if [[ "${1:-}" == "--source" ]]; then
  lake env lean --run tests/integration/CandidateCorpus.lean "$work"/*.i
fi
