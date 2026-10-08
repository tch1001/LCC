#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
unset LCC_BUILD_MEMORY_KIB
work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-build-selftest.XXXXXX")"
trap 'printf "Build selftest artifacts: %s\n" "$work"' EXIT
fixture="$work/checkout"
mkdir -p "$fixture/tools" "$fixture/LCC/Cparser" "$work/fake-bin"
cp "$root/tools/build.sh" "$fixture/tools/build.sh"

fail() {
  printf 'build selftest: %s\n' "$*" >&2
  exit 1
}

export LC_ALL=C
shopt -s nullglob
expected_targets=()
for source in "$root"/LCC/Cparser/Parser_v_*.lean; do
  cp "$source" "$fixture/LCC/Cparser/${source##*/}"
  if ! grep -Eq '^[[:space:]]*import[[:space:]].*LCC[.]Cparser[.]Parser_v_' \
      "$fixture/LCC/Cparser/${source##*/}"; then
    target="${source#"$root"/}"
    target="${target%.lean}"
    expected_targets+=("${target//\//.}")
  fi
done
[ "${#expected_targets[@]}" -gt 0 ] || fail 'no source validator inventory'
printf '%s\n' "${expected_targets[@]}" > "$work/expected-inventory.txt"

fake_lake="$work/fake-bin/lake"
cat > "$fake_lake" <<'FAKE_LAKE'
#!/usr/bin/env bash
set -euo pipefail
if flock -n "$LCC_RELEASE_BUILD_LOCK" true; then
  printf '%s\n' 'fake Lake ran without the shared build lock' >&2
  exit 96
fi
call_index=0
if [ -f "$FAKE_LAKE_LOG/count" ]; then
  read -r call_index < "$FAKE_LAKE_LOG/count"
fi
call_index=$((call_index + 1))
printf '%s\n' "$call_index" > "$FAKE_LAKE_LOG/count"
printf '%s\0' "$@" > "$FAKE_LAKE_LOG/$call_index.args"
printf '%s\n' "$LEAN_NUM_THREADS" > "$FAKE_LAKE_LOG/$call_index.threads"
ulimit -S -v > "$FAKE_LAKE_LOG/$call_index.memory"
pwd > "$FAKE_LAKE_LOG/$call_index.cwd"
if [ "$call_index" = "${FAKE_LAKE_FAIL_CALL:-}" ]; then exit 67; fi
FAKE_LAKE
chmod +x "$fake_lake"

run_build() {
  local label="$1" threads="$2" fail_call="$3"
  shift 3
  current_log="$work/$label"
  mkdir -p "$current_log"
  local settings=("LAKE=$fake_lake" "LCC_RELEASE_BUILD_LOCK=$current_log/build.lock"
    "LCC_BUILD_INVENTORY=$current_log/inventory.txt" "FAKE_LAKE_LOG=$current_log"
    "FAKE_LAKE_FAIL_CALL=$fail_call")
  if [ "$threads" != unset ]; then settings+=("LEAN_NUM_THREADS=$threads"); fi
  if [ "${LCC_BUILD_MEMORY_KIB+x}" = x ]; then
    settings+=("LCC_BUILD_MEMORY_KIB=$LCC_BUILD_MEMORY_KIB")
  fi
  build_status=0
  env -u LEAN_NUM_THREADS -u LCC_BUILD_MEMORY_KIB "${settings[@]}" \
    timeout 20s bash "$fixture/tools/build.sh" "$@" \
    > "$current_log/output.log" 2>&1 || build_status=$?
}

check_calls() {
  local log="$1" threads="$2" count="$3"
  local call_index
  [ "$(cat "$log/count")" -eq "$count" ] || fail "unexpected call count in $log"
  for ((call_index = 1; call_index <= count; call_index++)); do
    [ "$(cat "$log/$call_index.threads")" = "$threads" ] || fail 'thread limit was not forwarded'
    [ "$(cat "$log/$call_index.cwd")" = "$fixture" ] || fail 'Lake ran outside the checkout'
  done
  flock -n "$log/build.lock" true || fail 'build lock was not released'
}

check_priming() {
  local log="$1" limit="$2" call_index=0 target
  cmp "$work/expected-inventory.txt" "$log/inventory.txt" || fail 'priming inventory differs'
  for target in "${expected_targets[@]}"; do
    call_index=$((call_index + 1))
    [ "$call_index" -le "$limit" ] || break
    printf '%s\0' build "$target" > "$work/expected.args"
    cmp "$work/expected.args" "$log/$call_index.args" || fail 'priming order or target coverage differs'
  done
}

priming_count="${#expected_targets[@]}"
final_call=$((priming_count + 1))
run_build default unset ''
[ "$build_status" -eq 0 ] || fail 'default build failed'
check_calls "$current_log" 2 "$final_call"
check_priming "$current_log" "$priming_count"
printf '%s\0' build LCC lcc clightgen > "$work/expected.args"
cmp "$work/expected.args" "$current_log/$final_call.args" || fail 'default final targets differ'
expected_memory_limit="$(ulimit -S -v)"
if [ "$expected_memory_limit" = unlimited ] || [ "$expected_memory_limit" -gt 41943040 ]; then
  expected_memory_limit=41943040
fi
for ((call_index = 1; call_index <= final_call; call_index++)); do
  [ "$(cat "$current_log/$call_index.memory")" = "$expected_memory_limit" ] || fail 'default memory cap was not inherited'
done

run_build forwarded 3 '' LCC.Cparser.Parse '-Kfixture=value with spaces'
[ "$build_status" -eq 0 ] || fail 'requested-target build failed'
check_calls "$current_log" 3 "$final_call"
check_priming "$current_log" "$priming_count"
printf '%s\0' build LCC.Cparser.Parse '-Kfixture=value with spaces' > "$work/expected.args"
cmp "$work/expected.args" "$current_log/$final_call.args" || fail 'requested arguments changed'

LCC_BUILD_MEMORY_KIB=1048576 run_build memory-limited 2 ''
[ "$build_status" -eq 0 ] || fail 'bounded-memory fake build failed'
check_calls "$current_log" 2 "$final_call"
expected_memory_limit="$(ulimit -S -v)"
if [ "$expected_memory_limit" = unlimited ] || [ "$expected_memory_limit" -gt 1048576 ]; then
  expected_memory_limit=1048576
fi
for ((call_index = 1; call_index <= final_call; call_index++)); do
  [ "$(cat "$current_log/$call_index.memory")" = "$expected_memory_limit" ] || fail 'memory limit was not inherited'
done
(
  ulimit -S -v 524288
  run_build inherited-memory 2 ''
  [ "$build_status" -eq 0 ] || fail 'inherited-memory fake build failed'
  check_calls "$current_log" 2 "$final_call"
  for ((call_index = 1; call_index <= final_call; call_index++)); do
    [ "$(cat "$current_log/$call_index.memory")" = 524288 ] || fail 'stricter inherited memory limit was raised'
  done
)

run_build priming-failure 2 2
[ "$build_status" -eq 67 ] || fail 'priming failure status was lost'
check_calls "$current_log" 2 2
check_priming "$current_log" 2

run_build final-failure 2 "$final_call"
[ "$build_status" -eq 67 ] || fail 'final build failure status was lost'
check_calls "$current_log" 2 "$final_call"

invalid_index=0
for threads in '' 0 -1 1.5 two '2 3' +2 02; do
  invalid_index=$((invalid_index + 1))
  run_build "invalid-threads-$invalid_index" "$threads" ''
  [ "$build_status" -eq 2 ] || fail 'invalid thread limit was accepted'
  [ ! -e "$current_log/count" ] || fail 'invalid thread limit launched Lake'
done

invalid_index=0
for memory_limit in '' 0 -1 1.5 unlimited; do
  invalid_index=$((invalid_index + 1))
  LCC_BUILD_MEMORY_KIB="$memory_limit" run_build "invalid-memory-$invalid_index" 2 ''
  [ "$build_status" -eq 2 ] || fail 'invalid memory limit was accepted'
  [ ! -e "$current_log/count" ] || fail 'invalid memory limit launched Lake'
done

printf '%s\n' 'import LCC.Cparser.Parser_auto' \
  > "$fixture/LCC/Cparser/Parser_v_zz_selftest_future.lean"
cat > "$fixture/LCC/Cparser/Parser_v_aa_selftest_aggregate.lean" <<'LEAN'
/- outer /- nested -/ -- not a line comment -/
import LCC.Cparser.Parser_auto
  LCC.Cparser.Parser_v_zz_selftest_future -- real dependency on a later line
set_option linter.unusedVariables false
LEAN
printf '%s\n' 'import LCC.Cparser.Parser_v_aa_selftest_aggregate' \
  > "$fixture/LCC/Cparser/Parser_v_ab_selftest_aggregate.lean"
run_build discovered 2 ''
[ "$build_status" -eq 0 ] || fail 'new validator was not discovered'
check_calls "$current_log" 2 "$((final_call + 1))"
printf '%s\0' build LCC.Cparser.Parser_v_zz_selftest_future > "$work/expected.args"
cmp "$work/expected.args" "$current_log/$final_call.args" || fail 'new validator was not primed before final build'
{ cat "$work/expected-inventory.txt"; printf '%s\n' LCC.Cparser.Parser_v_zz_selftest_future; } \
  > "$work/expanded-inventory.txt"
cmp "$work/expanded-inventory.txt" "$current_log/inventory.txt" || fail 'dependency aggregates were not excluded exactly'

lock_log="$work/lock-contention"
mkdir -p "$lock_log"
exec 7>"$lock_log/build.lock"
flock 7
env LAKE="$fake_lake" LEAN_NUM_THREADS=2 LCC_RELEASE_BUILD_LOCK="$lock_log/build.lock" \
  LCC_BUILD_INVENTORY="$lock_log/inventory.txt" FAKE_LAKE_LOG="$lock_log" \
  FAKE_LAKE_FAIL_CALL= \
  timeout 20s bash "$fixture/tools/build.sh" > "$lock_log/output.log" 2>&1 &
build_process=$!
for ((attempt = 0; attempt < 100; attempt++)); do
  if grep -Fq 'Waiting for build lock:' "$lock_log/output.log"; then break; fi
  sleep 0.02
done
grep -Fq 'Waiting for build lock:' "$lock_log/output.log" || fail 'wrapper did not reach lock acquisition'
[ ! -e "$lock_log/count" ] || fail 'Lake launched while another process held the lock'
flock -u 7
exec 7>&-
wait "$build_process" || fail 'build did not resume after lock release'
check_calls "$lock_log" 2 "$((final_call + 1))"

for malformed in missing cycle header empty; do
  case "$malformed" in
    missing) printf '%s\n' 'import LCC.Cparser.Parser_v_missing_selftest' ;;
    cycle) printf '%s\n' 'import LCC.Cparser.Parser_v_zz_selftest_future' ;;
    header) printf '%s\n' 'import "unrecognized"' ;;
    empty) printf '%s' '' ;;
  esac > "$fixture/LCC/Cparser/Parser_v_zz_selftest_future.lean"
  run_build "malformed-$malformed" 2 ''
  [ "$build_status" -ne 0 ] || fail "malformed dependency inventory accepted: $malformed"
  [ ! -e "$current_log/count" ] || fail "malformed inventory launched Lake: $malformed"
done

printf 'build selftest passed: %s validators, exact ordering/coverage, arguments, failures, threads, memory, discovery, and lock\n' "$priming_count"
