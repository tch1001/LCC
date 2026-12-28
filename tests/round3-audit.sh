#!/usr/bin/env bash
# The experiments of docs/progress/Round3-audit.md, one section each. Every
# section prints `ok` or `FOUND` lines; a `FOUND` line is a case in which an
# accepted program does something else than its theorem's result. They are
# expected where the audit names a premise that the real system does not
# meet, and the script fails only if one appears that is not listed there.
#
#   usage: TEXT=<compiled tests/integration/TextCorpus.lean> tests/round3-audit.sh [SECTION ...]
#   sections: x86 text library start aarch64 arm (default: all)
#
# Needs COMPCERT_ROOT (ccomp's runtime and headers), the built executables
# lcc, lcc-arm and aarch64-source, gcc, clang, bwrap and Python with unicorn.
# Calls `lake env lean`; on the shared host run the script under lean-job.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root=${COMPCERT_ROOT:-..}
export RUNTIME=${RUNTIME:-$root/runtime} CCOMP=${CCOMP:-$root/ccomp}
export CCOMP_INCLUDE="$RUNTIME/include"
# Not under /tmp: the processes below run with an empty /tmp of their own.
mkdir -p .lake
work=${OUT:-$(mktemp -d "$PWD/.lake/round3-audit.XXXXXX")}
[ -n "${OUT:-}" ] || trap 'rm -rf "$work"' EXIT
mkdir -p "$work"
lcc=.lake/build/bin/lcc
[ $# -gt 0 ] || set -- x86 text library start aarch64 arm
unexpected=0

# Run an x86-64 image without network and with a read-only file system.
native() { # IMAGE OUT [full]
  local status=0
  if [ "${3:-}" = full ]; then
    # The standard output is a device without room: every write fails.
    timeout -k 1 10 bwrap --ro-bind / / --dev /dev --tmpfs /tmp --unshare-all --die-with-parent "$1" < /dev/null > /dev/full 2> /dev/null || status=$?
    : > "$2"
  else
    timeout -k 1 10 bwrap --ro-bind / / --dev /dev --tmpfs /tmp --unshare-all --die-with-parent "$1" < /dev/null > "$2" 2> /dev/null || status=$?
  fi
  echo "exit $status" >> "$2"
}

# The checker on one text and its image; the evaluator's result goes to DIR.
checked() { # SRC IMAGE DIR
  (ulimit -s unlimited; SYSTEM_HEADERS=1 "$TEXT" "${BUDGET:-1000000}" "$3" "$1" "$2") > "$3/verdict"
  grep -q "^$(basename "$1") $2 accepted" "$3/verdict"
}

# One text: is the image accepted, and does it run as the evaluator says?
compare() { # LABEL SRC IMAGE DIR EXPECTED [full]
  local label=$1 src=$2 image=$3 dir=$4 expected=$5
  if ! checked "$src" "$image" "$dir"; then
    echo "ok     $label: not accepted ($(tail -1 "$dir/verdict" | cut -c1-100))"; return
  fi
  local how
  how=$(sed -n "s|^$(basename "$src") $image \(accepted.*\)|\1|p" "$dir/verdict" | tail -1)
  if [ ! -f "$dir/$(basename "$src").out" ]; then
    echo "ok     $label: $how, but the text has no value in the model, so the theorem says nothing"; return
  fi
  native "$image" "$dir/native" "${6:-}"
  if cmp -s "$dir/native" "$dir/$(basename "$src").out"; then
    echo "ok     $label: $how; the process does what the text does ($(tr '\n' ' ' < "$dir/native" | cut -c1-60))"
  else
    echo "FOUND  $label: $how; the text gives '$(tr '\n' '~' < "$dir/$(basename "$src").out" | cut -c1-70)', the process '$(tr '\n' '~' < "$dir/native" | cut -c1-70)'"
    [ "$expected" = differs ] || unexpected=1
  fi
}

for section in "$@"; do
  echo "== $section"
  case $section in
  x86)
    # Unchanged files of the corpus, from the raw text to the linked image.
    : "${TEXT:?TEXT must name the compiled tests/integration/TextCorpus.lean}"
    for src in tests/c/13_globals_init.c tests/c/15_printf.c tests/c/05_switch.c tests/c/18_float.c; do
      for model in -pie -no-pie; do
        dir=$work/x86-$(basename "$src" .c)$model; mkdir -p "$dir"
        # shellcheck disable=SC2046
        "$lcc" $(sed -n '1s|^// FLAGS: *||p' "$src") -stdlib "$RUNTIME" "$model" "$src" -o "$dir/image"
        compare "$(basename "$src") $model" "$src" "$dir/image" "$dir" same
      done
    done
    ;;
  library)
    # The model of the C library against the C library.
    : "${TEXT:?}"
    for case in short:differs order:differs count:same count:differs:full; do
      IFS=: read -r name expected full <<< "$case"
      dir=$work/library-$name${full:+-full}; mkdir -p "$dir"
      "$lcc" -stdlib "$RUNTIME" -no-pie "tests/audit/$name.c" -o "$dir/image"
      compare "$name.c${full:+, standard output without room}" "tests/audit/$name.c" "$dir/image" "$dir" "$expected" "$full"
    done
    # One call of printf in each program. Known to differ: `hh` and `h` with
    # numbers that do not fit (the model follows CompCert's interpreter).
    # `%#.3o` differed until the model was corrected (one zero too many).
    n=0
    while IFS= read -r line; do
      n=$((n + 1)); dir=$work/library-format-$n; mkdir -p "$dir"
      printf '#include <stdio.h>\nint main(void) {\n  double z = 0.0;\n  %s\n  return 0;\n}\n' "$line" > "$dir/format$n.c"
      "$lcc" -stdlib "$RUNTIME" -no-pie "$dir/format$n.c" -o "$dir/image" 2> /dev/null
      case $line in *'%hhd|%hhu'*|*'%hd|%hu'*) expected=differs ;; *) expected=same ;; esac
      compare "$line" "$dir/format$n.c" "$dir/image" "$dir" "$expected"
    done < tests/audit/formats.txt
    ;;
  start)
    # Code that runs before `main` is outside of the theorem.
    : "${TEXT:?}"
    dir=$work/start; mkdir -p "$dir"
    gcc -c tests/audit/before.c -o "$dir/before.o"
    "$lcc" -stdlib "$RUNTIME" -no-pie tests/c/13_globals_init.c "$dir/before.o" -o "$dir/image"
    compare "13_globals_init.c linked with a function that runs before main" tests/c/13_globals_init.c "$dir/image" "$dir" differs
    ;;
  text)
    # The image of one text is refused for a text that differs in one place,
    # and the image of the changed text is accepted for it.
    : "${TEXT:?}"
    dir=$work/text; mkdir -p "$dir"
    src=tests/c/13_globals_init.c
    "$lcc" -stdlib "$RUNTIME" -no-pie "$src" -o "$dir/old"
    n=0; refused=0; own=0
    for edit in 's/g1 = 7/g1 = 8/' 's/{1, 2, 3, 4}/{1, 2, 3, 5}/' "s/'z'/'y'/" 's/"hello"/"hellp"/' 's/s % 100/s % 101/' \
        's/g2\[0\] + g2\[3\]/g2[0] - g2[3]/' 's/&g1/\&g2[1]/' 's/{5, 6}/{6, 5}/' 's/msg\[4\]/msg[3]/' 's/int g2\[4\]/int g2[5]/'; do
      n=$((n + 1))
      sed "$edit" "$src" > "$dir/changed$n.c"
      cmp -s "$src" "$dir/changed$n.c" && { echo "FOUND  the edit $edit changes nothing"; unexpected=1; continue; }
      "$lcc" -stdlib "$RUNTIME" -no-pie "$dir/changed$n.c" -o "$dir/new$n"
      if checked "$dir/changed$n.c" "$dir/old" "$dir"; then
        echo "FOUND  the old image is accepted for the text with $edit"; unexpected=1
      else refused=$((refused + 1)); fi
      if checked "$dir/changed$n.c" "$dir/new$n" "$dir"; then own=$((own + 1)); fi
    done
    echo "ok     $n changed texts: the image of the unchanged text is refused for $refused, and $own are accepted with their own image"
    ;;
  aarch64)
    # From the raw text to a static executable with a proved output.
    for src in tests/c/13_globals_init.c tests/c/08_recursion.c tests/aarch64-executable/hello.c; do
      name=$(basename "$src" .c); dir=$work/aarch64; mkdir -p "$dir"
      status=0
      .lake/build/bin/aarch64-source linux "$src" --elf "$dir/$name.elf" > "$dir/$name.out" 2> "$dir/$name.err" || status=$?
      verdict=$(tail -1 "$dir/$name.err")
      case $verdict in
        executable*) ;;
        *) echo "ok     $name.c: no file ($verdict)"; continue ;;
      esac
      sed 's/^[a-z]* \([0-9]*\).*/\1/' <<< "$verdict" > "$dir/$name.stack"
      echo "$status" > "$dir/$name.status"
      lake env lean --run tests/Round3Audit.lean aarch64 "$dir/$name.elf" "$(cat "$dir/$name.stack")" | tail -1
      if python3 -B tests/aarch64-elf.py "$dir" "$name=$src" > "$dir/$name.run" 2>&1; then
        echo "ok     $name.c: $verdict, proved status $status; $(tail -1 "$dir/$name.run")"
      else
        echo "FOUND  $name.c: $(tail -1 "$dir/$name.run")"; unexpected=1
      fi
    done
    ;;
  arm)
    # From an unchanged C file (preprocessed by clang) to a static executable.
    dir=$work/arm; mkdir -p "$dir"
    for src in tests/c/13_globals_init.c tests/c/03_if_while.c; do
      name=$(basename "$src" .c)
      clang --target=arm-none-eabihf -march=armv7-a -mfpu=vfpv3-d16 -mfloat-abi=hard -marm -E -std=c99 -U__GNUC__ \
        -U__clang__ -U__SIZEOF_INT128__ -D__COMPCERT__ "-D__COMPCERT_WCHAR_TYPE__=unsigned int" -nostdinc \
        -I tests/arm/include -I "$RUNTIME/include" -w -o "$dir/$name.i" "$src"
      .lake/build/bin/lcc-arm -static -target armv7a-eabihf -marm -stack 65536 "$dir/$name.i" -o "$dir/$name.elf"
      lake env lean --run tests/Round3Audit.lean arm "$dir/$name.elf" 65536 | tail -1
      gcc -w -O0 "$src" -o "$dir/$name.native"
      want=0; "$dir/$name.native" > /dev/null || want=$?
      got=$(python3 -B - "$dir/$name.elf" <<'PY'
import importlib.util, sys
from pathlib import Path
spec = importlib.util.spec_from_file_location("arm_static", "tests/arm-static.py")
static = importlib.util.module_from_spec(spec)
spec.loader.exec_module(static)
result = static.Process(static.run.Target("armv7a-eabihf"), Path(sys.argv[1])).run(60)
print(result[1] if isinstance(result, tuple) else result)
PY
)
      if [ "$got" = "$want" ]; then echo "ok     $name.c: the process ends with status $got, as the native program"
      else echo "FOUND  $name.c: status $got, native $want"; unexpected=1; fi
    done
    ;;
  *) echo "unknown section $section"; exit 2 ;;
  esac
done
exit $unexpected
