#!/usr/bin/env bash
# Strict assembly receipt for the full corpus and string-literal probes.
# This does not build LCC, link or run the corpus. Raw byte equality is
# required, including literal names and section order. The original four
# residual cases retain their additional canonical-form checks.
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
for command_name in timeout python3 sha256sum cc objcopy diff awk cmp find sort xargs grep cp head basename; do
  command -v "$command_name" >/dev/null 2>&1 || {
    echo "missing command: $command_name" >&2
    exit 1
  }
done
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" true >/dev/null 2>&1 || {
  echo "invalid TIMEOUT or TIMEOUT_KILL_AFTER" >&2
  exit 1
}

# Crossing each resize threshold checks bucket splitting and collision-chain
# order. Wide strings sharing their first nine characters also exercise the
# ten-meaningful-value hash limit (the kind consumes one of those ten).
mkdir -p "$output_dir/generated"
python3 - "$output_dir/generated" <<'PY'
from pathlib import Path
import sys

out = Path(sys.argv[1])
for n in (10, 128, 129, 256, 257, 300):
    values = [f'"key{i}"' for i in range(n)]
    # Repeated keys must not create extra bindings or trigger extra resizes.
    values += values[:3]
    (out / f"strings_{n}.c").write_text(
        'static const char *keys[] = {' + ','.join(values) + '};\n'
        'int main(void) { unsigned sum=0; int i; '
        f'for(i=0;i<{len(values)};i++) sum += keys[i][0]; '
        'return sum & 255; }\n')

for n in (10, 129, 257):
    values = [f'L"same-nine-prefix-{i}"' for i in range(n)]
    values += ['L""', 'L"\\x10000\\x7fffffff"', 'L"same-nine-prefix-0"']
    (out / f"wide_{n}.c").write_text(
        'static const int *keys[] = {' + ','.join(values) + '};\n'
        'int main(void) { unsigned sum=0; int i; '
        f'for(i=0;i<{len(values)};i++) sum += keys[i][0]; '
        'return sum & 255; }\n')

(out / "bytes_and_names.c").write_text(r'''
int __stringlit_1 = 1, __stringlit_3 = 3;
static const char *keys[] = {
  "", "\000", "a\000b", "\377\200", "a", "ab", "abc", "abcd", "abcde",
  "\303\251", "duplicate", "duplicate"
};
static const int *wide[] = {L"", L"Hi", L"\000a", L"Hi"};
int main(void) {
  unsigned sum = __stringlit_1 + __stringlit_3; int i;
  for (i=0; i<12; i++) sum += (unsigned char)keys[i][0];
  for (i=0; i<4; i++) sum += wide[i][0];
  return sum & 255;
}
''')
(out / "discovery_order.c").write_text(r'''
static int take(const char *a, const char *b, const char *c) {
  return a[0] + b[0] + c[0];
}
int main(void) {
  int n = take("arg-a", "arg-b", "arg-c"), i;
  const char *p;
  if (n) n += "then"[0]; else n += "else"[0];
  for (i="init"[0]; i<"test"[0]; i += "step"[0]) n += "body"[0];
  p = n ? "yes" : "no";
  n += "left"[0] + "right"[0];
  n += ("comma-left"[0], "comma-right"[0]);
  n += "and-left"[0] && "and-right"[0];
  n += "or-left"[0] || "or-right"[0];
  p = __builtin_sel(n, "sel-yes", "sel-no");
  return (n + p[0]) & 255;
}
''')
PY

sources=("$here"/c/*.c "$output_dir"/generated/*.c)
sha256sum "$LCC" "$CCOMP" >"$output_dir/compiler-hashes.before"
printf 'case\traw_diff_lines\tliterals\tcanonical_sha256\ttext_sha256\tref_asm_sha256\tlcc_asm_sha256\n' \
  >"$output_dir/receipt.tsv"

for source_file in "${sources[@]}"; do
  case_name="$(basename "$source_file" .c)"
  flags=()
  first_line="$(head -n 1 "$source_file")"
  if [[ "$first_line" == '// FLAGS: '* ]]; then
    read -r -a flags <<<"${first_line#'// FLAGS: '}"
  fi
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
      "$CCOMP" "${flags[@]}" -S u.c -o u.s >compile.out 2>compile.err
  )
  (
    cd "$lcc_dir"
    timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" \
      "$LCC" "${flags[@]}" -S u.c -o u.s >compile.out 2>compile.err
  )

  diff_status=0
  diff -u "$ref_dir/u.s" "$lcc_dir/u.s" >"$case_dir/raw.diff" || diff_status=$?
  [ "$diff_status" -le 1 ] || exit "$diff_status"
  raw_diff_lines="$(grep -c '^[+-][^+-]' "$case_dir/raw.diff" || true)"
  if [ "$diff_status" -ne 0 ]; then
    echo "assembly mismatch: $case_name (see $case_dir/raw.diff)" >&2
    exit 1
  fi

  literal_count="$(grep -c '^__stringlit_[0-9]*:' "$ref_dir/u.s" || true)"
  canonical_sha='-'
  case "$case_name" in
    49_hashtable|52_strlib|59_statemachine|64_knr)
      canonical_result="$(python3 -B "$here/assembly-normalize.py" \
        --write-left "$ref_dir/canonical.s" \
        --write-right "$lcc_dir/canonical.s" \
        --report "$ref_dir/u.s" "$lcc_dir/u.s")"
      IFS=$'\t' read -r literal_count canonical_sha <<<"$canonical_result"
      ;;
  esac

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
printf 'assembly byte-identical: %s/%s\n' "${#sources[@]}" "${#sources[@]}"
printf 'assembly review artifacts: %s\n' "$output_dir"
