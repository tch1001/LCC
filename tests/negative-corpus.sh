#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
upstream="${CCOMP:-$root/../ccomp}"
config="${COMPCERT_CONFIG:-$root/../compcert.ini}"
time_limit="${NEGATIVE_TIMEOUT:-15s}"
kill_after="${NEGATIVE_KILL_AFTER:-2s}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

command -v timeout >/dev/null 2>&1 || {
  printf '%s\n' 'negative corpus requires GNU timeout' >&2
  exit 1
}
command -v sha256sum >/dev/null 2>&1 || {
  printf '%s\n' 'negative corpus requires sha256sum' >&2
  exit 1
}
test -x "$compiler" || {
  printf 'LCC compiler is not executable: %s\n' "$compiler" >&2
  exit 1
}
test -x "$upstream" || {
  printf 'upstream compiler is not executable: %s\n' "$upstream" >&2
  exit 1
}
test -r "$config" || {
  printf 'CompCert configuration is not readable: %s\n' "$config" >&2
  exit 1
}

cat > "$work/invalid-declarator.c" <<'EOF'
int (*broken)(;
EOF

cat > "$work/duplicate-specifiers.c" <<'EOF'
unsigned signed int value;
EOF

cat > "$work/bad-alignment.c" <<'EOF'
_Alignas(3) int value;
EOF

cat > "$work/invalid-asm-constraint.c" <<'EOF'
int f(int x) {
  __asm__ volatile ("" : "=z" (x));
  return x;
}
EOF

cat > "$work/invalid-asm-register.c" <<'EOF'
int f(void) {
  __asm__ volatile ("" : : : "not_a_register");
  return 0;
}
EOF

cat > "$work/invalid-scalar-initializer.c" <<'EOF'
int value = { .member = 1 };
EOF

cat > "$work/missing-goto-label.c" <<'EOF'
int f(void) {
  goto missing;
  return 0;
}
EOF

cat > "$work/break-outside-loop.c" <<'EOF'
int f(void) {
  break;
  return 0;
}
EOF

fail() {
  printf 'negative corpus failure: %s\n' "$*" >&2
  exit 1
}

run_rejection() {
  local executable="$1"
  local label="$2"
  local name="$3"
  local category_pattern="$4"
  local output="$work/$name-$label.log"
  local assembly="$work/$name-$label.s"
  local extra=()
  local status

  case "$name" in
    invalid-asm-*) extra=(-finline-asm) ;;
  esac

  set +e
  COMPCERT_CONFIG="$config" timeout --kill-after="$kill_after" "$time_limit" \
    "$executable" -std=c11 -S "${extra[@]}" "$work/$name.c" -o "$assembly" \
    >"$output" 2>&1
  status=$?
  set -e

  if [ "$status" -eq 0 ]; then
    fail "$label accepted $name"
  fi
  case "$status" in
    124|137) fail "$label timed out while rejecting $name" ;;
    125|126|127) fail "timeout could not execute $label for $name (status $status)" ;;
  esac
  if [ "$status" -ge 128 ]; then
    fail "$label terminated by signal while rejecting $name (status $status)"
  fi
  if grep -Eiq \
      'uncaught exception|stack overflow|segmentation fault|assertion failed|internal error|panic' \
      "$output"; then
    sed -n '1,40p' "$output" >&2
    fail "$label emitted a crash signature for $name"
  fi
  if ! grep -Eiq 'error|fatal|syntax|unsupported|illegal|unrecognized|invalid' "$output"; then
    sed -n '1,40p' "$output" >&2
    fail "$label produced no broad rejection diagnostic for $name"
  fi
  if ! grep -Eiq "$category_pattern" "$output"; then
    sed -n '1,40p' "$output" >&2
    fail "$label diagnostic did not identify the $name category"
  fi

  RUN_STATUS="$status"
}

run_case() {
  local name="$1"
  local category_pattern="$2"
  local upstream_status
  local lcc_status

  run_rejection "$upstream" upstream "$name" "$category_pattern"
  upstream_status="$RUN_STATUS"
  run_rejection "$compiler" lcc "$name" "$category_pattern"
  lcc_status="$RUN_STATUS"
  printf 'ok %-28s upstream=%s lcc=%s\n' "$name" "$upstream_status" "$lcc_status"
}

compiler_hash="$(sha256sum "$compiler" | awk '{print $1}')"
upstream_hash="$(sha256sum "$upstream" | awk '{print $1}')"
printf 'lcc sha256: %s\n' "$compiler_hash"
printf 'upstream sha256: %s\n' "$upstream_hash"

run_case invalid-declarator 'syntax|declar|expected'
run_case duplicate-specifiers 'specifier|duplicate|combination'
run_case bad-alignment 'align|power of 2'
run_case invalid-asm-constraint 'asm|constraint|result'
run_case invalid-asm-register 'asm|register|clobber'
run_case invalid-scalar-initializer 'initializer|member|scalar'
run_case missing-goto-label 'goto|label|undeclared'
run_case break-outside-loop 'break|loop|switch'

printf '%s\n' 'negative corpus checks passed'
