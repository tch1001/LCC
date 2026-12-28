#!/usr/bin/env bash
# How far each C file gets from its raw text, as a table: to the bytes of the
# images that lcc links (PIE and no-PIE) for all runs, to the bytes after one
# run of the expanded Asm, to the expanded Asm only, or which check refuses it.
# A text without a value under the model of the C library is counted apart:
# the checks pass, but the theorems are about texts that return.
# The checks are those of TextCorpus.lean and TextStages.lean with the headers
# of the system. They are the premises of the theorems `translate…_correct`;
# this script is a count, not a proof.
#   usage: text-coverage.sh [FILE.c ...]      (default: tests/c/*.c)
# TEXT and STAGES name the two compiled tests; without them the script compiles
# them. OUT keeps the lines of both tools. JOBS (4) files at a time, each with
# LIMIT (1800) seconds and BUDGET (1000000) steps for the evaluation of the text.
# With KEEP=1 a file whose lines are in OUT from an earlier run is not run again.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/text-coverage.XXXXXX")
trap 'rm -rf "$work"' EXIT
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-${COMPCERT_ROOT:-..}/runtime}
[ $# -gt 0 ] || set -- tests/c/*.c
text=${TEXT:-$work/text}
stages=${STAGES:-$work/stages}
[ -n "${TEXT:-}" ] || tests/lean-native.sh tests/integration/TextCorpus.lean "$text" > "$work/log" 2>&1 ||
  { tail -5 "$work/log" >&2; exit 2; }
[ -n "${STAGES:-}" ] || tests/lean-native.sh tests/integration/TextStages.lean "$stages" > "$work/log" 2>&1 ||
  { tail -5 "$work/log" >&2; exit 2; }
out=${OUT:-$work/out}
mkdir -p "$out"
ulimit -s unlimited
export CCOMP_INCLUDE="$runtime/include" SYSTEM_HEADERS=1 lcc runtime text stages out work
export BUDGET=${BUDGET:-1000000} LIMIT=${LIMIT:-1800} KEEP=${KEEP:-}

one() {
  local src=$1 name images=() model
  set -o pipefail
  name=$(basename "$src" .c)
  if [ -n "${KEEP:-}" ] && [ -s "$out/$name.stage" ] && [ -s "$out/$name.text" ]; then return 0; fi
  for model in -pie -no-pie; do
    # shellcheck disable=SC2046
    if "$lcc" $(sed -n '1s|^// FLAGS: *||p' "$src") -stdlib "$runtime" "$model" "$src" -o "$work/$name$model" 2> /dev/null
    then images+=("$work/$name$model"); fi
  done
  "$stages" "$src" > "$out/$name.stage" 2> /dev/null || true
  mkdir -p "$work/$name.d"
  # First the checks that need neither a run nor a value (budget 0), so that they are known when the
  # evaluation of the text takes too long. What this call says about values and runs is left out.
  "$text" 0 "$work/$name.d" "$src" "${images[@]}" 2> /dev/null |
    sed -e "s|$work/$name||" -e '/has no value/d' -e '/says nothing/d' -e '/after a run/d' > "$out/$name.text" || true
  timeout "$LIMIT" "$text" "$BUDGET" "$work/$name.d" "$src" "${images[@]}" 2> /dev/null | sed "s|$work/$name||" >> "$out/$name.text" ||
    echo "$name.c no result within $LIMIT s" >> "$out/$name.text"
  rm -rf "$work/$name"-pie "$work/$name"-no-pie "$work/$name.d"
}
export -f one
printf '%s\n' "$@" | xargs -P "${JOBS:-4}" -I{} bash -c 'one "$1"' _ {}

python3 -I - "$out" "$@" <<'PY'
import os, re, sys
out, files = sys.argv[1], sys.argv[2:]
rows = {}
for f in files:
    name = os.path.basename(f)[:-2]
    stage = open('%s/%s.stage' % (out, name)).read().strip().split(' ', 1)[-1]
    lines = open('%s/%s.text' % (out, name)).read().splitlines()
    image = {}
    for l in lines:
        m = re.match(r'\S+ (-pie|-no-pie) (.*)', l)
        if m and 'may not have' not in m[2]:
            image.setdefault(m[1], []).append(m[2])
    library = not any('may not have a C library' in l for l in lines)
    def best(ls):
        if any(l == 'accepted' for l in ls): return 0
        if any(l.startswith('accepted if') for l in ls): return 1
        if any(l.startswith('accepted after a run') for l in ls): return 2
        return 3
    if not stage.startswith('accepted'):
        rows[name] = ('refused', stage)
    else:
        level = max([best(image.get(k, [])) for k in ('-pie', '-no-pie')])
        late = any('no result within' in l for l in lines)
        if any('says nothing' in l or 'has no value' in l for l in lines):
            rows[name] = ('none', 'the text has no value under the model of the library')
        elif late and level == 3:
            rows[name] = ('asm', 'the evaluation of the text takes too long')
        elif level == 3:
            rows[name] = ('asm', 'the image is refused')
        else:
            kind = ['every run', 'every run, or `free` inside a block', 'after one run'][level]
            if level == 2 and any('with an `exit` that returns' in l for l in lines):
                kind += ', for a library whose `exit` returns'
            if 'without a bound' in stage and level < 2: kind += ', or the stack overflows'
            if level == 2 and any('case of a stack overflow' in l for l in lines): kind += ', or the stack overflows'
            if any('has a value up to' in l for l in lines): kind += ', up to `exit` or `abort`'
            if late: kind += ' (the value of the text was not seen within the time)'
            rows[name] = ('image', kind + ('' if library else ' (no C library by the imports)'))
groups = {}
for name, key in rows.items():
    groups.setdefault(key, []).append(name[:2] if re.match(r'\d\d_', name) else name)
titles = {'image': 'To the bytes of both images', 'asm': 'To the expanded Asm only',
          'none': 'The checks pass, but no theorem has a case', 'refused': 'Refused'}
print('| Reach | Case | Files | Which |\n| --- | --- | --- | --- |')
for kind in ('image', 'asm', 'none', 'refused'):
    for key in sorted((k for k in groups if k[0] == kind), key=lambda k: -len(groups[k])):
        print('| %s | %s | %d | %s |' % (titles[kind], key[1], len(groups[key]), ' '.join(sorted(groups[key]))))
print('\n%d files' % len(rows))
PY
