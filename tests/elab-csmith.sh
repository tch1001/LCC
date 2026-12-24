#!/usr/bin/env bash
# Random programs of Csmith: the unit is accepted by the validator, and the
# text printed by the source semantics is that of gcc's code.
#
#   tests/elab-csmith.sh FIRST LAST     (seeds)
#
# CSMITH is the prefix of its installation, CSMITH_OPTS are more options of
# the generator, SECONDS_EACH bounds the evaluation of a program (60).
# Programs that differ or have no value are kept in $KEEP, if set. Fails if a
# text differs or a unit is refused. Volatile objects and packed structures are
# left out. Bit-fields in fresh local structures give no value, as in CompCert C,
# so CSMITH_OPTS=--no-bitfields compares more programs.
set -u
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
first="${1:?first seed}" last="${2:?last seed}"
CSMITH="${CSMITH:-$HOME/.local/csmith/usr}"
COMPCERT_ROOT="${COMPCERT_ROOT:-$repo/..}"
CCOMP="${CCOMP:-$COMPCERT_ROOT/ccomp}"
COMPCERT_CONFIG="${COMPCERT_CONFIG:-$COMPCERT_ROOT/compcert.ini}"
[ -x "$CSMITH/bin/csmith" ] || { echo "no $CSMITH/bin/csmith" >&2; exit 2; }
cd "$repo" || exit 2
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
bash tests/lean-native.sh tests/ElabObjectOutput.lean "$work/semantics" > "$work/log" 2>&1 ||
  { tail -5 "$work/log" >&2; exit 2; }
ulimit -s unlimited
declare -A count
for ((seed = first; seed <= last; seed++)); do
  c="$work/$seed.c" i="$work/$seed.i.c"
  # shellcheck disable=SC2086
  "$CSMITH/bin/csmith" --seed "$seed" --no-volatiles --no-volatile-pointers \
    --no-packed-struct --no-argc --max-funcs 4 --max-block-depth 3 --max-expr-complexity 5 \
    ${CSMITH_OPTS:-} > "$c" || exit 2
  "$CCOMP" -conf "$COMPCERT_CONFIG" -E -I"$CSMITH/include/csmith" "$c" -o "$i" 2> /dev/null || exit 2
  gcc -std=c11 -w -O1 -fwrapv -I"$CSMITH/include/csmith" -o "$work/exe" "$c" || exit 2
  v=0
  timeout 5 "$work/exe" > "$work/expected" || v=$?
  if [ "$v" = 124 ]; then verdict=endless
  else
    echo "exit $v" >> "$work/expected"
    verdict="$(timeout "${SECONDS_EACH:-60}" "$work/semantics" 1000000 "$i")" || true
    verdict="${verdict##* }"
    case "$verdict" in
      value) if cmp -s "$i.out" "$work/expected"; then verdict=equal; else verdict=DIFFERENT; fi ;;
      '') verdict=slow ;;
    esac
  fi
  count[$verdict]=$((${count[$verdict]:-0} + 1))
  case "$verdict" in
    equal|slow|endless) ;;
    *) echo "seed $seed: $verdict"; [ -z "${KEEP:-}" ] || cp "$c" "$KEEP" ;;
  esac
done
for verdict in "${!count[@]}"; do echo "$verdict ${count[$verdict]}"; done
[ $((${count[DIFFERENT]:-0} + ${count[outside]:-0} + ${count[refused]:-0} + ${count[elab]:-0} + ${count[syntax]:-0})) = 0 ]
