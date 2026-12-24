#!/usr/bin/env bash
# Compile a Lean test with a `main` to native code. The interpreter is too
# slow for the evaluation of whole programs.
# usage: lean-native.sh TEST.lean OUTPUT [OBJECTS]
# The modules that the test imports must be built. Their object files are kept
# in the directory OBJECTS (.lake/native) and made again when the C code changes.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
test="$(realpath "$1")"
output="$(realpath -m "$2")"
objects="$(realpath -m "${3:-$root/.lake/native}")"
mkdir -p "$objects"
cd "$root"

python3 -I - "$test" "$objects" > "$objects/modules" <<'PY'
import os, re, sys
test, objects = sys.argv[1:]
seen, todo = set(), [test]
while todo:
    for line in open(todo.pop()):
        found = re.match(r'\s*import\s+(LCC[\w.]*)', line)
        if found and found[1] not in seen:
            seen.add(found[1])
            todo.append(found[1].replace('.', '/') + '.lean')
        elif re.match(r'(namespace|open|def|theorem)\b', line):
            break
print('\n'.join(sorted(seen)))
PY

compile() {
  local code=".lake/build/ir/${1//.//}.c" object="$2/$1.o"
  [ -f "$code" ] || { echo "not built: $1" >&2; exit 1; }
  if [ ! "$object" -nt "$code" ]; then
    lake env leanc -c -O2 -o "$object.new" "$code"
    mv "$object.new" "$object"
  fi
}
export -f compile
xargs -P "${JOBS:-2}" -I{} bash -c 'compile "$1" "$2"' _ {} "$objects" < "$objects/modules"

lake env lean -c "$output.c" "$test"
sed "s|^|$objects/|; s|$|.o|" "$objects/modules" > "$objects/list"
lake env leanc -o "$output" "$output.c" "@$objects/list"
