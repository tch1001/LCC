#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir "$work/success" "$work/failure" "$work/assembler-failure"
cp "$root/tests/c/01_return42.c" "$work/success/trace.c"
cp "$root/tests/c/01_return42.c" "$work/failure/trace.c"
cp "$root/tests/c/01_return42.c" "$work/assembler-failure/late.c"

assert_tmp_empty() {
  local directory="$1"
  if find "$directory" -mindepth 1 -print -quit | grep -q .; then
    printf 'temporary files were not cleaned from %s:\n' "$directory" >&2
    find "$directory" -mindepth 1 -maxdepth 1 -print >&2
    exit 1
  fi
}

(
  cd "$work/success"
  "$compiler" -dall -S trace.c -o trace.s
  for suffix in parsed.c compcert.c light.c cm ltl mach s; do
    test -s "trace.$suffix"
  done
  for pass in {0..8}; do
    test -s "trace.rtl.$pass"
  done
  gcc trace.s -o trace
  status=0
  ./trace || status=$?
  test "$status" -eq 42
  "$compiler" -g -S trace.c -o trace-debug.s
  gcc -c trace-debug.s -o trace-debug.o
)

(
  cd "$work/failure"
  mkdir tmp
  mkdir trace.cm
  printf '%s\n' stale > trace.s
  if TMPDIR="$PWD/tmp" "$compiler" -dclight -dcminor -S trace.c -o trace.s \
      > failure.out 2>&1; then
    printf '%s\n' 'dump write failure was silently accepted' >&2
    exit 1
  fi
  test -s trace.light.c
  test ! -e trace.s
  grep -Fq "written: Clight='trace.light.c'" failure.out
  grep -Fq "unwritten: Cminor='trace.cm'" failure.out
  assert_tmp_empty "$PWD/tmp"
)

cat > "$work/failing-tool" <<'FAILING_TOOL'
#!/usr/bin/env bash
set -euo pipefail

mode="$1"
shift
case "$mode" in
  prepro)
    exec gcc "$@"
    ;;
  assembler)
    output=""
    previous=""
    input=""
    for argument in "$@"; do
      if [ "$previous" = -o ]; then
        output="$argument"
        previous=""
      elif [ "$argument" = -o ]; then
        previous=-o
      fi
      input="$argument"
    done
    printf '%s\n' "$input" > "${ASSEMBLER_INPUT_LOG:?}"
    printf '%s\n' stale > "$output"
    exit 37
    ;;
  linker)
    exit 98
    ;;
  *)
    exit 97
    ;;
esac
FAILING_TOOL
chmod +x "$work/failing-tool"

sed \
  -e "s|^prepro=.*|prepro=$work/failing-tool prepro|" \
  -e "s|^asm=.*|asm=$work/failing-tool assembler|" \
  -e "s|^linker=.*|linker=$work/failing-tool linker|" \
  -e 's|^has_runtime_lib=.*|has_runtime_lib=false|' \
  -e 's|^has_standard_headers=.*|has_standard_headers=false|' \
  "${COMPCERT_ROOT:-$root/..}/compcert.ini" > "$work/failing.ini"

(
  cd "$work/assembler-failure"
  mkdir tmp
  if TMPDIR="$PWD/tmp" ASSEMBLER_INPUT_LOG="$PWD/assembler-input.log" \
      "$compiler" -conf "$work/failing.ini" -dclight -dcminor \
      -c late.c -o late.o > failure.out 2>&1; then
    printf '%s\n' 'assembler failure was silently accepted' >&2
    exit 1
  fi
  grep -Fq 'assembler command failed with exit code 37' failure.out
  test -s late.light.c
  test -s late.cm
  test ! -e late.o
  assembly_input="$(cat assembler-input.log)"
  test ! -e "$assembly_input"
  assert_tmp_empty "$PWD/tmp"
)
printf '%s\n' 'pipeline smoke checks passed'
