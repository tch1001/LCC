#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
upstream="${COMPCERT_ROOT:-$root/..}"
work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-parser-generator.XXXXXX")"
trap 'printf "Parser generator artifacts: %s\n" "$work"' EXIT

test -r "$upstream/cparser/Parser.v"
sha256sum "$upstream/cparser/Parser.v" "$root/tools/translate_parser.py" \
  "$root/LCC/Cparser/Cabs.lean" > "$work/inputs.sha256"
cd "$root"
python3 tools/translate_parser.py --src "$upstream/cparser/Parser.v" \
  --out "$work/generated" > "$work/generation.stdout" 2> "$work/generation.stderr"

find "$work/generated" -maxdepth 1 -type f -name '*.lean' -printf '%f\n' \
  | sort > "$work/generated-files.txt"
rg -l '^  GENERATED FILE — DO NOT EDIT\.$' LCC/Cparser/Parser*.lean \
  | sed 's|.*/||' | sort > "$work/source-files.txt"
cmp "$work/source-files.txt" "$work/generated-files.txt"
while IFS= read -r filename; do
  cmp "$work/generated/$filename" "$root/LCC/Cparser/$filename"
done < "$work/generated-files.txt"
sha256sum -c "$work/inputs.sha256"
printf 'Parser generator checks passed: %s byte-identical modules\n' \
  "$(wc -l < "$work/generated-files.txt")"
