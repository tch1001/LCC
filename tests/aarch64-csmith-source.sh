#!/usr/bin/env bash
# Random programs of Csmith from their raw text to ELF files with
# tests/aarch64-executable.sh, the headers of Csmith included. The files run in
# the emulator, and the checksums are compared with those of gcc.
#
#   tests/aarch64-csmith-source.sh FIRST LAST     (seeds)
#
# Volatile variables and packed structures are outside of the fragment.
# Programs that need more than a second natively are left out.
# CSMITH is the prefix of the installation, CSMITH_OPTS are more options, WORK is
# a directory for all files. For the other variables see aarch64-executable.sh.
set -u
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
first="${1:?first seed}" last="${2:?last seed}"
CSMITH="${CSMITH:-$HOME/.local/csmith/usr}"
[ -x "$CSMITH/bin/csmith" ] || { echo "no $CSMITH/bin/csmith" >&2; exit 2; }
work="${WORK:-$repo/.lake/aarch64-csmith-source}"
mkdir -p "$work/include" "$work/csmith"
cat > "$work/include/custom_stdint_x86.h" <<'H'
typedef signed char int8_t; typedef short int16_t; typedef int int32_t; typedef long int64_t;
typedef unsigned char uint8_t; typedef unsigned short uint16_t; typedef unsigned uint32_t; typedef unsigned long uint64_t;
H
cat > "$work/include/custom_limits.h" <<'H'
#define INT8_MIN (-128)
#define INT8_MAX 127
#define UINT8_MAX 255
#define INT16_MIN (-32768)
#define INT16_MAX 32767
#define UINT16_MAX 65535
#define INT32_MIN (-2147483647 - 1)
#define INT32_MAX 2147483647
#define UINT32_MAX 4294967295U
#define INT64_MIN (-9223372036854775807L - 1)
#define INT64_MAX 9223372036854775807L
#define UINT64_MAX 18446744073709551615UL
#define FLT_MAX 0x1.fffffep+127f
#define DBL_MAX 0x1.fffffffffffffp+1023
#define FLT_MIN 0x1p-126f
#define DBL_MIN 0x1p-1022
#define fabs(x) __builtin_fabs(x)
#define fabsf(x) ((float) __builtin_fabs(x))
H
includes=(-I "$work/include" -I "$CSMITH/include/csmith")
files=() slow=0
cd "$work/csmith" || exit 2
for ((seed = first; seed <= last; seed++)); do
  file="$work/csmith/$seed.c"
  # shellcheck disable=SC2086
  { echo "// FLAGS: -fstruct-passing -DCSMITH_MINIMAL -DNO_PRINTF ${includes[*]}"
    "$CSMITH/bin/csmith" --seed "$seed" --no-argc --no-volatiles --no-volatile-pointers --no-packed-struct \
      ${CSMITH_OPTS:-}; } > "$file" || exit 2
  gcc -w -O1 -funsigned-char -DCSMITH_MINIMAL -DNO_PRINTF "${includes[@]}" -o "$work/native" "$file" || exit 2
  timeout 1 "$work/native" > /dev/null
  if [ $? = 124 ]; then slow=$((slow + 1)); else files+=("$file"); fi
done
echo "seeds $first to $last, $slow programs left out"
[ ${#files[@]} -eq 0 ] || LIBRARY=1 MALLOC=1 WORK="$work/out" exec "$repo/tests/aarch64-executable.sh" "${files[@]}"
