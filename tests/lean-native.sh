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

lake env lean -R "$(dirname "$test")" -c "$output.c" "$test"
sed "s|^|$objects/|; s|$|.o|" "$objects/modules" > "$objects/list"

# Proofs import modules of Mathlib, whose code is not linked. Their
# initializers do nothing here. The compiler can share specialized functions
# with these modules, whose code is copied. Any other use of their code is an
# error of the linker.
python3 -I - "$output.c" "$objects/modules" > "$output.stubs.c" <<'PY'
import re, sys
files = [sys.argv[1]] + ['.lake/build/ir/' + m.strip().replace('.', '/') + '.c' for m in open(sys.argv[2])]
names = set()
for f in files:
    names.update(re.findall(r'^lean_object\* (initialize_\w+)\(uint8_t builtin\);', open(f).read(), re.M))
print('#include <lean/lean.h>\nlean_object* initialize_Std(uint8_t builtin);')
for n in sorted(names):
    if not re.match(r'initialize_(LCC_|Init|Std|Lean)', n):
        print('LEAN_EXPORT lean_object* %s(uint8_t builtin) { return initialize_Std(builtin); }' % n)
PY
link() { lake env leanc -o "$output" "$output.c" "$output.stubs.c" "@$objects/list"; }
for _ in 1 2 3 4; do
  if link 2> "$output.log"; then exit 0; fi
  python3 -I - "$output.log" >> "$output.stubs.c" <<'PY' || break
import glob, re, sys
missing = set(re.findall(r'undefined symbol: (lp_(?:mathlib|batteries)_\w*___at___\w+)', open(sys.argv[1]).read()))
if not missing: sys.exit(1)
for f in glob.iglob('.lake/packages/*/.lake/build/ir/**/*.c', recursive=True):
    text = open(f).read()
    for n in sorted(missing):
        d = re.search(r'^LEAN_EXPORT [\w*]+ %s\([^;{}]*\)\{.*?^\}\n(?=LEAN_EXPORT|static|lean_object)' % n, text, re.M | re.S)
        if d:
            for callee in sorted(set(re.findall(r'\b(?:lp|lean)_\w+', d[0])) - {n}):
                print(*re.findall(r'^(?:LEAN_EXPORT )?[\w*]+ %s\([^;{}]*\);' % callee, text, re.M)[:1])
            print(d[0])
            missing.remove(n)
    if not missing: break
PY
done
link
