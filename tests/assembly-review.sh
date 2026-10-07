#!/usr/bin/env bash
# Focused assembly receipt for the four known string-literal-order residuals.
# This does not build LCC, link or run the corpus, or accept instruction
# reordering.  Its constrained canonical form permits only complete
# .rodata.str1.1 string-literal block permutation and content-based renaming
# of __stringlit_N symbols.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"

CCOMP="${CCOMP:-$root/../ccomp}"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
TIMEOUT="${TIMEOUT:-60}"
TIMEOUT_KILL_AFTER="${TIMEOUT_KILL_AFTER:-5}"

if [ $# -gt 1 ]; then
  echo "usage: tests/assembly-review.sh [new-or-empty-output-directory]" >&2
  exit 2
fi
if [ $# -eq 1 ]; then
  output_dir="$1"
  mkdir -p "$output_dir"
  if find "$output_dir" -mindepth 1 -print -quit | grep -q .; then
    echo "output directory is not empty: $output_dir" >&2
    exit 2
  fi
else
  output_dir="$(mktemp -d "${TMPDIR:-/tmp}/lcc-assembly-review.XXXXXX")"
fi
output_dir="$(cd "$output_dir" && pwd)"

[ -x "$CCOMP" ] || { echo "no ccomp at $CCOMP" >&2; exit 1; }
[ -x "$LCC" ] || { echo "no lcc at $LCC" >&2; exit 1; }
[ -r "$here/assembly-normalize.py" ] || {
  echo "missing assembly normalizer: $here/assembly-normalize.py" >&2
  exit 1
}
for command_name in timeout python3 sha256sum cc objcopy diff awk cmp find sort xargs grep cp; do
  command -v "$command_name" >/dev/null 2>&1 || {
    echo "missing command: $command_name" >&2
    exit 1
  }
done
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" true >/dev/null 2>&1 || {
  echo "invalid TIMEOUT or TIMEOUT_KILL_AFTER" >&2
  exit 1
}

cases=(49_hashtable 52_strlib 59_statemachine 64_knr)
sha256sum "$LCC" "$CCOMP" >"$output_dir/compiler-hashes.before"
printf 'case\traw_diff_lines\tliterals\tcanonical_sha256\ttext_sha256\tref_asm_sha256\tlcc_asm_sha256\n' \
  >"$output_dir/receipt.tsv"

for case_name in "${cases[@]}"; do
  source_file="$here/c/$case_name.c"
  case_dir="$output_dir/$case_name"
  ref_dir="$case_dir/ref"
  lcc_dir="$case_dir/lcc"
  mkdir -p "$ref_dir" "$lcc_dir"
  cp "$source_file" "$ref_dir/u.c"
  cp "$source_file" "$lcc_dir/u.c"
  sha256sum "$source_file" >"$case_dir/source.sha256"

  (
    cd "$ref_dir"
    timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" \
      "$CCOMP" -S u.c -o u.s >compile.out 2>compile.err
  )
  (
    cd "$lcc_dir"
    timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" \
      "$LCC" -S u.c -o u.s >compile.out 2>compile.err
  )

  diff_status=0
  diff -u "$ref_dir/u.s" "$lcc_dir/u.s" >"$case_dir/raw.diff" || diff_status=$?
  [ "$diff_status" -le 1 ] || exit "$diff_status"
  raw_diff_lines="$(grep -c '^[+-][^+-]' "$case_dir/raw.diff" || true)"

  canonical_result="$(python3 -B "$here/assembly-normalize.py" \
    --write-left "$ref_dir/canonical.s" \
    --write-right "$lcc_dir/canonical.s" \
    --report "$ref_dir/u.s" "$lcc_dir/u.s")"
  IFS=$'\t' read -r literal_count canonical_sha <<<"$canonical_result"

  cc -c "$ref_dir/u.s" -o "$ref_dir/u.o"
  cc -c "$lcc_dir/u.s" -o "$lcc_dir/u.o"
  objcopy --dump-section .text="$ref_dir/text.bin" "$ref_dir/u.o"
  objcopy --dump-section .text="$lcc_dir/text.bin" "$lcc_dir/u.o"
  cmp "$ref_dir/text.bin" "$lcc_dir/text.bin"

  text_sha="$(sha256sum "$ref_dir/text.bin" | awk '{print $1}')"
  ref_asm_sha="$(sha256sum "$ref_dir/u.s" | awk '{print $1}')"
  lcc_asm_sha="$(sha256sum "$lcc_dir/u.s" | awk '{print $1}')"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$case_name" "$raw_diff_lines" "$literal_count" "$canonical_sha" \
    "$text_sha" "$ref_asm_sha" "$lcc_asm_sha" >>"$output_dir/receipt.tsv"
done

sha256sum "$LCC" "$CCOMP" >"$output_dir/compiler-hashes.after"
cmp "$output_dir/compiler-hashes.before" "$output_dir/compiler-hashes.after"
find "$output_dir" -type f ! -name artifact-sha256.txt -print0 | sort -z | \
  xargs -0 sha256sum >"$output_dir/artifact-sha256.txt"

cat "$output_dir/receipt.tsv"
printf 'assembly review artifacts: %s\n' "$output_dir"
