#!/usr/bin/env bash
# The value of each raw C text under the source semantics with the model of
# the C library (TextCorpus.lean without images), next to the native run of
# gcc's code: printed text and exit status. Only a text with a value is a case
# of the theorems `translate…_correct`. A text without one is tried with `exit`
# and `abort` as functions that make a mark and return (LCC/Cparser/ObjectExit.lean);
# then the events before the mark and the status are compared. A unit that is
# refused is tried with -fstruct-passing. This is a test, not a proof.
#   usage: text-values.sh FILE.c ...
# TEXT names the compiled TextCorpus.lean; without it the script compiles it.
# OUT keeps the values. JOBS (4) files at a time, each with LIMIT (120) seconds
# and BUDGET (2000000) steps. The exit status is 1 if a value differs.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/text-values.XXXXXX")
trap 'rm -rf "$work"' EXIT
runtime=$(realpath "${RUNTIME:-${COMPCERT_ROOT:-$here/..}/runtime}")
text=${TEXT:-$work/text}
[ -n "${TEXT:-}" ] || "$here/tests/lean-native.sh" "$here/tests/integration/TextCorpus.lean" "$text" > "$work/log" 2>&1 ||
  { tail -5 "$work/log" >&2; exit 2; }
out=${OUT:-$work/out}
mkdir -p "$out"
ulimit -s unlimited
export CCOMP_INCLUDE="$runtime/include" SYSTEM_HEADERS=1 text out work here
export BUDGET=${BUDGET:-2000000} LIMIT=${LIMIT:-120}

one() {
  local src name dir status how end
  src=$(realpath "$1")
  name=$(basename "$src" .c)
  dir=$work/$name
  mkdir -p "$dir"
  how=
  for flags in "" -fstruct-passing; do
    status=0
    (cd "$here" && TEXT_FLAGS=$flags timeout "$LIMIT" "$text" "$BUDGET" "$dir" "$src" > "$dir/lines" 2> /dev/null) || status=$?
    if [ "$status" = 124 ]; then echo "$name.c no result within $LIMIT s" >> "$dir/lines"
    elif [ "$status" != 0 ]; then echo "$name.c no result" >> "$dir/lines"; fi
    grep -q 'refused$' "$dir/lines" || break
    how=", with -fstruct-passing"
  done
  if [ -f "$dir/$name.c.out" ]; then
    end=
    if grep -q 'has a value up to' "$dir/lines"; then end=" up to \`exit\` or \`abort\`"; fi
    if gcc -w -O0 -o "$dir/native" "$src" -lm 2> /dev/null ||
       gcc -w -O0 -std=gnu89 -o "$dir/native" "$src" -lm 2> /dev/null; then
      status=0
      (cd "$dir" && timeout 20 ./native > native.out 2> /dev/null < /dev/null) || status=$?
      echo "exit $status" >> "$dir/native.out"
      if cmp -s "$dir/native.out" "$dir/$name.c.out"; then echo "$name equal$end" > "$out/$name.value"
      else echo "$name different$end" > "$out/$name.value"; cp "$dir/$name.c.out" "$out/$name.out"; fi
    else echo "$name value$end, not compiled by gcc" > "$out/$name.value"; fi
  elif grep -q 'refused$' "$dir/lines"; then echo "$name refused" > "$out/$name.value"
  elif grep -q 'no result within' "$dir/lines"; then echo "$name no result within the time" > "$out/$name.value"
  elif grep -q 'no result$' "$dir/lines"; then echo "$name no result" > "$out/$name.value"
  else echo "$name no value$how" > "$out/$name.value"; fi
  rm -rf "$dir"
}
export -f one
printf '%s\n' "$@" | xargs -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {}

python3 -I - "$out" "$@" <<'PY'
import os, sys
out, files = sys.argv[1], sys.argv[2:]
groups = {}
for f in files:
    name = os.path.basename(f)[:-2]
    try: kind = open('%s/%s.value' % (out, name)).read().strip().split(' ', 1)[1]
    except OSError: kind = 'no result'
    groups.setdefault(kind, []).append(name)
rank = ['equal', 'different', 'value', 'no value', 'no result within the time', 'no result', 'refused']
def key(kind): return ([i for i, r in enumerate(rank) if kind.startswith(r)] + [len(rank)])[0], kind
def title(kind):
    if kind.startswith('equal'): return 'a value' + kind[5:] + ', equal to the native run'
    if kind.startswith('different'): return 'a value' + kind[9:] + ' that differs from the native run'
    return kind
print('| The text has | Files | Examples |\n| --- | --- | --- |')
for kind in sorted(groups, key=key):
    names = groups[kind]
    print('| %s | %d | %s |' % (title(kind), len(names), ' '.join(names[:6])))
print('\n%d files' % len(files))
sys.exit(1 if any(k.startswith('different') for k in groups) else 0)
PY
