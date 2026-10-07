#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
compiler="${LCC:-$root/.lake/build/bin/lcc}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
unset COMPCERT_CONFIG

fail() {
  printf 'lexer smoke: %s\n' "$*" >&2
  exit 1
}

expect_failure() {
  local source_file="$1"
  local expected="$2"
  local output_file="$work/$(basename "$source_file").out"
  local status=0

  timeout --kill-after=2s 10s "$compiler" -S "$source_file" -o "$work/out.s" \
    >"$output_file" 2>&1 || status=$?
  test "$status" -eq 2 || fail "expected controlled error for $(basename "$source_file"), got $status"
  if ! grep -Fq "$expected" "$output_file"; then
    cat "$output_file" >&2
    fail "missing diagnostic: $expected"
  fi
}

test -x "$compiler" || fail "no executable compiler at $compiler"

printf '%s\n' '# 73 "mapped.c"' > "$work/escape.i"
printf '%s' 'char *ok = "é"; char *bad = "x\q";' >> "$work/escape.i"
expect_failure "$work/escape.i" \
  "mapped.c:73:34: error: incorrect escape sequence '\\q'"

printf '%s\n' '# 80 "literal.c"' > "$work/literal.i"
printf '%s' 'char *s = "é' >> "$work/literal.i"
expect_failure "$work/literal.i" \
  "literal.c:80:14: error: missing terminating '\"' character"

printf '%s\n' '# 90 "comment.c"' 'int x; /* α' > "$work/comment.i"
printf '%s' 'still open' >> "$work/comment.i"
expect_failure "$work/comment.i" \
  'comment.c:91:11: error: unterminated comment'

printf '\000' > "$work/nul.i"
expect_failure "$work/nul.i" "invalid symbol '\\000'"
if od -An -tu1 "$work/nul.i.out" | grep -Eq '(^|[[:space:]])0([[:space:]]|$)'; then
  fail 'NUL diagnostic contains a raw zero byte'
fi

printf '\001' > "$work/control.i"
expect_failure "$work/control.i" "invalid symbol '\\001'"

printf '\\' > "$work/backslash.i"
expect_failure "$work/backslash.i" "invalid symbol '\\\\'"

printf 'é' > "$work/nonascii.i"
expect_failure "$work/nonascii.i" "invalid symbol '\\195'"

awk 'BEGIN {
  for (line = 0; line < 12000; line++) print "name 0 1.25e-2 '\''a'\'' u8\"é\" /* α */"
}' > "$work/bulk.i"
printf '%s\n' '# 99 "bulk.c"' '"é\q"' >> "$work/bulk.i"
test "$(wc -c < "$work/bulk.i")" -le 1048576 || fail 'bulk fixture exceeds 1 MiB'
expect_failure "$work/bulk.i" "bulk.c:99:6: error: incorrect escape sequence '\\q'"

printf '%s\n' 'lexer smoke checks passed'
