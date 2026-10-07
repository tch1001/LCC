#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
reference="${CCOMP:-$root/../ccomp}"
runtime="${RUNTIME:-$root/../runtime}"
export COMPCERT_CONFIG="${COMPCERT_CONFIG:-$root/../compcert.ini}"
work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-input-robustness.XXXXXX")"
trap 'printf "Input robustness artifacts: %s\n" "$work"' EXIT

test -x "$compiler"
test -x "$reference"
sha256sum "$compiler" "$reference" > "$work/compilers.sha256"

python3 - "$work" <<'PY'
import pathlib
import sys

length = 262144
payload = "a" * length + r"\000\042\134\377"
body = f"""
int main(void) {{
  unsigned int index;
  for (index = 0; index < {length}; index++)
    if (payload[index] != 97) return 1;
  if (payload[{length}] != 0 || payload[{length + 1}] != 34) return 3;
  if (payload[{length + 2}] != 92 || payload[{length + 3}] != 255) return 4;
  if (payload[{length + 4}] != 0) return 5;
  return 0;
}}
"""
directory = pathlib.Path(sys.argv[1])
array = 'static const unsigned char payload[] = "' + payload + '";\n'
array += f'typedef char size_check[sizeof(payload) == {length + 5} ? 1 : -1];\n'
literal = 'static const char *payload = "' + payload + '";\n'
literal_body = body.replace(f"payload[{length + 3}]", f"(unsigned char)payload[{length + 3}]")
(directory / "array.i").write_text(array + body, encoding="ascii")
(directory / "literal.i").write_text(literal + literal_body, encoding="ascii")
PY

for fixture in array literal; do
  for name in reference candidate; do
    executable="$reference"
    if [ "$name" = candidate ]; then executable="$compiler"; fi
    /usr/bin/time -f '%e' -o "$work/$fixture-$name.seconds" \
      timeout --kill-after=5s 30s "$executable" -stdlib "$runtime" "$work/$fixture.i" \
        -o "$work/$fixture-$name.exe" > "$work/$fixture-$name.stdout" \
        2> "$work/$fixture-$name.stderr"
    timeout --kill-after=2s 5s "$work/$fixture-$name.exe"
  done
  printf '256 KiB %s: reference=%ss candidate=%ss\n' "$fixture" \
    "$(cat "$work/$fixture-reference.seconds")" "$(cat "$work/$fixture-candidate.seconds")"
done

printf 'char *payload = "\342(\241";\n' > "$work/invalid-utf8.i"
set +e
timeout --kill-after=2s 5s "$compiler" -S "$work/invalid-utf8.i" \
  -o "$work/invalid-utf8.s" > "$work/invalid.stdout" 2> "$work/invalid.stderr"
status=$?
set -e
test "$status" -eq 2
grep -Fq 'non UTF-8 data' "$work/invalid.stderr"
test ! -e "$work/invalid-utf8.s"

sha256sum -c "$work/compilers.sha256"
printf 'input robustness checks passed\n'
