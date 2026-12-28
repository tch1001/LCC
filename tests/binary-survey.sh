#!/usr/bin/env bash
# Which check refuses the image of each program of tests/c, and a table of
# the classes. Run at the repository root after building lcc and the modules
# which tests/BinaryCallsSurvey.lean imports. Nothing is executed: neither
# the programs nor their Asm.
# usage: tests/binary-survey.sh [-lines] [NUMBER | FILE.c]...
# With -lines the guarded lines are listed. The default is all of tests/c.
# The table counts a program as static if both its images, PIE and ET_EXEC,
# are accepted by checkImage or checkImageRaw.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
lcc=${LCC:-.lake/build/bin/lcc}
runtime=${RUNTIME:-../runtime}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

detail=()
if [ "${1:-}" = -lines ]; then detail=(-lines); shift; fi
if [ $# = 0 ]; then set -- tests/c/*.c; fi
tests/lean-native.sh tests/BinaryCallsSurvey.lean "$work/survey"
triples=()
for number in "$@"; do
  case $number in
    *.c) src=$number ;;
    *) src=$(ls tests/c/"$number"_*.c) ;;
  esac
  path="$work/${src##*/}"
  read -r -a flags <<< "$(sed -n 's,^// FLAGS: *,,p' "$src")"
  if ! "$lcc" -stdlib "$runtime" "${flags[@]}" -E "$src" > "$path.i" 2> /dev/null ||
     ! "$lcc" -stdlib "$runtime" "${flags[@]}" -c "$src" -o "$path.o" 2> /dev/null; then
    printf '%s\t-\trefused\tthe compiler\n' "$src" >> "$work/early"
    continue
  fi
  for model in -pie -no-pie; do
    "$lcc" -stdlib "$runtime" "$model" "$path.o" -o "$path$model"
    triples+=("$src" "$path.i" "$path$model")
  done
done
touch "$work/early"
{ cat "$work/early"; "$work/survey" "${detail[@]}" "${triples[@]}"; } | tee "$work/all"
# One class per program: static, run or refused, and the reasons of the worse image.
python3 -I - "$work/all" <<'PY'
import collections, re, sys
rows = collections.OrderedDict()
for line in open(sys.argv[1]):
    if line.startswith(' '): continue
    f = line.rstrip('\n').split('\t')
    if len(f) < 4: continue
    rows.setdefault(f[0], []).append((f[2], f[3]))
order = {'static': 0, 'run': 1, 'refused': 2}
kinds = collections.Counter()
members = collections.defaultdict(list)
classes = collections.defaultdict(list)
needs = collections.defaultdict(list)
def feature(part):
    if 'with an index' in part: return 'index'
    if part.startswith('comparison'): return 'comparison'
    if part.startswith('call'): return 'call through a register'
    if part.startswith('code of'): return 'library code'
    return 'pointer'
for src, vs in rows.items():
    worst = max(vs, key=lambda v: order[v[0]])
    kinds[worst[0]] += 1
    number = re.sub(r'^.*/(\d+)_.*$', r'\1', src)
    members[worst[0]].append(number)
    if worst[0] == 'static': continue
    if worst[0] == 'refused':
        why = re.sub(r'^.*line \d+: ', '', worst[1])
        why = re.sub(r': .*$', '', why)
        why = re.sub(r'^(function|variable) \S+: ', r'\1: ', why)
        classes[('refused', why)].append(number)
    else:
        parts = [re.sub(r'^\d+ ', '', part) for part in worst[1].split('; ')]
        for part in parts:
            classes[('run', part)].append(number)
        needs[' + '.join(sorted({feature(part) for part in parts}))].append(number)
print()
print('programs: %d, static: %d, with a run of the Asm at best: %d, refused: %d' %
      (len(rows), kinds['static'], kinds['run'], kinds['refused']))
for kind in ('static', 'run', 'refused'):
    print('%-8s %2d  %s' % (kind + ':', len(members[kind]), ' '.join(members[kind])))
for (kind, why), numbers in sorted(classes.items(), key=lambda x: (x[0][0], -len(x[1]))):
    print('%-8s %2d  %-55s %s' % (kind, len(numbers), why, ' '.join(numbers)))
# What each program with a run would need at once: guards on accesses with
# an index, on other accesses through pointers (loads, stores, copies of
# bytes, string moves), on comparisons, on calls through registers, and the
# code of conversion functions.
for why, numbers in sorted(needs.items(), key=lambda x: (-len(x[1]), x[0])):
    print('%-8s %2d  %-55s %s' % ('needs', len(numbers), why, ' '.join(numbers)))
PY
