#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG LCC_PROFILE_PASSES
cd "$work"

cat > "$work/pressure.c" <<'EOF'
extern void escape(void);
int pressure(int first, int second, int third, int fourth, int fifth, int sixth)
{
  escape();
  return first + second + third + fourth + fifth + sixth;
}
EOF
printf '#pragma reserve_register rbx\n' > "$work/reserved.c"
cat "$work/pressure.c" >> "$work/reserved.c"
for source in pressure reserved; do
  "$compiler" -fno-inline -S "$work/$source.c" -o "$work/$source.s"
  "$compiler" -fno-inline -timings -S "$work/$source.c" -o "$work/$source.timed.s" \
    > "$work/$source.timing"
  "$compiler" -fno-inline -dalloctrace -S "$work/$source.c" -o "$work/$source.traced.s"
  for mode in '' .timed .traced; do
    sed '/^# Command line:/d' "$work/$source$mode.s" > "$work/$source$mode.normalized"
  done
  cmp "$work/$source.normalized" "$work/$source.timed.normalized"
  cmp "$work/$source.normalized" "$work/$source.traced.normalized"
  grep -Fq -- '-------------- Initial XTL' "$work/$source.alloctrace"
  grep -Fq -- '-------------- Candidate allocation' "$work/$source.alloctrace"
done
grep -Eq '%[er]?bx|%bl|%bh' "$work/pressure.s"
if grep -Eq '%[er]?bx|%bl|%bh' "$work/reserved.s"; then
  printf '%s\n' 'reserved rbx appears in generated assembly' >&2
  exit 1
fi
cp "$work/pressure.s" "$work/single.s"
"$compiler" -fno-inline -S "$work/reserved.c" "$work/pressure.c"
sed '/^# Command line:/d' "$work/pressure.s" > "$work/multi.normalized"
cmp "$work/pressure.normalized" "$work/multi.normalized"

cat > "$work/main.c" <<'EOF'
extern int pressure(int, int, int, int, int, int);
void escape(void) {}
int main(void) { return pressure(1, 2, 3, 4, 5, 6) != 21; }
EOF
gcc "$work/reserved.s" "$work/main.c" -o "$work/probe"
"$work/probe"
printf '%s\n' 'allocation smoke checks passed'
