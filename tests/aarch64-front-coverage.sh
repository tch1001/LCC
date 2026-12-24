#!/usr/bin/env bash
# Counts what the AArch64 compiler does with the programs of tests/c, and
# prints the coverage table of docs/progress/Round3-aarch64-front.md.
#
#   tests/aarch64-front-coverage.sh [FILE.c ...]          (default: tests/c/*.c)
#
# For each program, with the FLAGS of its first line:
#
#   compiled    lcc-aarch64 -S succeeds, for Linux and for macOS. The front end
#               of this driver is not verified; from CompCert C on the
#               translation is the one of Compiler.transf_c_program_correct.
#   identical   the assembly text is the one of upstream ccomp for AArch64,
#               byte for byte ("prologue": apart from the prologue that lane
#               aarch64-back corrects). Needs the compilers of
#               tests/aarch64-upstream/build.sh in UPSTREAM.
#   emulator    the text, assembled and linked by clang and lld, runs in
#               Unicorn with the output and status of a reference build
#               (tests/aarch64-run.py). Needs UPSTREAM for vararg.S.
#   expanded    aarch64-run -coverage: do the theorems of ExpandedCompiler
#               apply, from CompCert C to expanded assembly?
#   text        tests/aarch64-executable.sh with LIBRARY=1 MALLOC=1: the raw
#               text, behind the C library of tests/aarch64-elf/include, to an
#               ELF file for Linux without a run of the text. An accepted file
#               has a theorem from its characters to the process; the refused
#               ones are counted by the check that refuses them.
#   run         tests/aarch64-source.txt, which tests/aarch64-source.sh keeps:
#               programs that a theorem covers only when the text is run.
#
#   UPSTREAM=<dir>       default .lake/upstream
#   COMPCERT_ROOT=<dir>  CompCert's sources with an x86-64 ccomp, for the
#                        reference builds; CCOMP and RUNTIME default to it
#   WORK=<dir>           keep the outputs there
#   JOBS=<n>             default 4
#   LIMIT=<seconds>      for one run in the emulator, default 600
set -u
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
bin="$repo/.lake/build/bin"
UP="${UPSTREAM:-$repo/.lake/upstream}"
export COMPCERT_ROOT="${COMPCERT_ROOT:-$repo/..}"
export CCOMP="${CCOMP:-$COMPCERT_ROOT/ccomp}" RUNTIME="${RUNTIME:-$COMPCERT_ROOT/runtime}"
export UPSTREAM="$UP" JOBS="${JOBS:-4}" LIMIT="${LIMIT:-600}"
for tool in lcc-aarch64 aarch64-run aarch64-source; do
  [ -x "$bin/$tool" ] || { echo "no $bin/$tool; run lake build $tool" >&2; exit 2; }
done
if [ -n "${WORK:-}" ]; then work="$WORK"; mkdir -p "$work"
else work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT; fi
work="$(cd "$work" && pwd)"
[ $# -gt 0 ] || set -- "$repo"/tests/c/*.c
files=()
for f in "$@"; do files+=("$(realpath "$f")"); done
total=${#files[@]}
cd "$repo" || exit 2

flags_of() { sed -n '1s|^// FLAGS: *||p' "$1"; }
export -f flags_of

# Without the reference compilers: the configurations that they come with.
configuration() {
  local system=$1 abi=standard cfi=true
  [ "$system" = linux ] || { abi=apple; cfi=false; }
  if [ -f "$UP/conf/$system.ini" ]; then echo "$UP/conf/$system.ini"; return; fi
  cat > "$work/$system.ini" <<EOF
stdlib_path=$RUNTIME
prepro=clang
linker=clang
asm=clang
prepro_options=--target=aarch64-linux-gnu -isystem /usr/include/x86_64-linux-gnu -U__GNUC__ -U__clang__ -U__clang_major__ -U__clang_minor__ -U__SIZEOF_INT128__ -E
asm_options=-c
linker_options=
arch=aarch64
model=default
abi=$abi
endianness=little
system=$system
has_runtime_lib=true
has_standard_headers=true
asm_supports_cfi=$cfi
response_file_style=gnu
pic_supported=true
EOF
  echo "$work/$system.ini"
}

# compiled, identical
one() {
  local system=$1 file=$2 name flags dir=$work/$1 include=$RUNTIME/include status
  name="$(basename "$file" .c)"
  read -ra flags < <(flags_of "$file")
  [ ! -d "$UP/ccomp-$system/runtime/include" ] || include="$UP/ccomp-$system/runtime/include"
  set -- -conf "$conf" -I "$include" ${flags[@]+"${flags[@]}"}
  if ! (cd "$dir" && "$bin/lcc-aarch64" "$@" -S "$file" -o "$name.lean.s") > "$dir/$name.log" 2>&1; then
    echo "$name rejected"; return
  fi
  if [ "$system" = linux ]; then
    local kept=() flag
    for flag in ${flags[@]+"${flags[@]}"}; do
      case "$flag" in -D*) ;; *) kept+=("$flag") ;; esac
    done
    (cd "$dir" && "$bin/lcc-aarch64" "$@" -E "$file" -o "$name.i") > "$dir/$name.i.log" 2>&1
    echo "$name: $("$bin/aarch64-run" linux -coverage ${kept[@]+"${kept[@]}"} "$dir/$name.i" 2>&1 | tail -n 1)" \
      > "$dir/$name.expanded"
  fi
  if [ ! -x "$UP/ccomp-$system/ccomp" ]; then echo "$name compiled"; return; fi
  mkdir -p "$dir/upstream"
  (cd "$dir/upstream" && "$UP/ccomp-$system/ccomp" "$@" -S "$file" -o "$name.lean.s") > "$dir/upstream/$name.log" 2>&1
  status=$?
  if [ "$status" -ne 0 ]; then echo "$name alone"
  elif ! cmp -s "$dir/$name.log" "$dir/upstream/$name.log"; then echo "$name messages"
  elif cmp -s "$dir/$name.lean.s" "$dir/upstream/$name.lean.s"; then echo "$name identical"
  elif ! diff "$dir/upstream/$name.lean.s" "$dir/$name.lean.s" | grep '^[<>]' |
      grep -qvP '^. \t(sub\tsp, sp, #\d+|movz\tx16, #\d+, lsl #0|add\tx16, sp, #\d+|stp\tx15, x30, \[(sp|x16), #\d+\]|\.cfi_adjust_cfa_offset\t\d+)$'
  then echo "$name prologue"
  else echo "$name different"; fi
}
export -f one
export bin work UP

count() { grep -c "$1" "$2"; }
declare -A compiled identical prologue other emulator
for system in linux macos; do
  mkdir -p "$work/$system"
  conf="$(configuration "$system")"
  export conf
  printf '%s\0' "${files[@]}" | xargs -0 -P "$JOBS" -I{} bash -c 'one "$1" "$2"' _ "$system" {} |
    sort > "$work/$system.results"
  compiled[$system]=$((total - $(count ' rejected$' "$work/$system.results")))
  identical[$system]=$(count ' identical$' "$work/$system.results")
  prologue[$system]=$(count ' prologue$' "$work/$system.results")
  other[$system]=$(grep -cE ' (alone|messages|different)$' "$work/$system.results")
  emulator[$system]="not run"
  if [ -f "$UP/ccomp-$system/runtime/aarch64/vararg.S" ]; then
    items=()
    for f in "${files[@]}"; do
      name="$(basename "$f" .c)"
      [ ! -f "$work/$system/$name.lean.s" ] || items+=("$name=$f")
    done
    python3 "$repo/tests/aarch64-run.py" "$system" "$work/$system" "${items[@]}" > "$work/$system.emulator" 2>&1
    agree=$(sed -n 's/^.*: \([0-9]*\) programs agree with clang, \([0-9]*\) with x86-64 CompCert, \([0-9]*\) do not$/\1 \2 \3/p' \
      "$work/$system.emulator")
    read -r a b c <<< "${agree:-0 0 ${#items[@]}}"
    emulator[$system]="$((a + b)), $c not"
  fi
done
reference() {
  if [ -x "$UP/ccomp-$1/ccomp" ]; then
    echo "${identical[$1]}, ${prologue[$1]} with the corrected prologue, ${other[$1]} other"
  else echo "no reference build"; fi
}

# expanded
cat "$work"/linux/*.expanded > "$work/expanded" 2> /dev/null
bounded=$(count ': covered, [0-9]* bytes of stack$' "$work/expanded")
unbounded=$(count ': covered, no static stack bound$' "$work/expanded")

# text
# Its status counts the refused programs as failures; here only a file that
# does something else than its text is one.
MALLOC=1 LIBRARY=1 WORK="$work/text" "$repo/tests/aarch64-executable.sh" "${files[@]}" > "$work/text.log" 2>&1
text_status=1
if grep -qE '^[0-9]+ executable files agree with gcc, [0-9]+ with x86-64 CompCert, 0 do not$' "$work/text.log" &&
   ! grep -E '^with stacks of ' "$work/text.log" | grep -qv ', 0 programs differ$'; then text_status=0; fi
verdicts="$work/text/verdicts"
exact=$(grep -cE ': translated [0-9]+$' "$verdicts")
exact_heap=$(grep -cE ': translated [0-9]+, with malloc$' "$verdicts")
fault=$(grep -cE ': translated [0-9]+, or a fault, margin [0-9]+$' "$verdicts")
fault_heap=$(grep -cE ': translated [0-9]+, with malloc, or a fault, margin [0-9]+$' "$verdicts")
accepted=$(grep -cE ': translated ' "$verdicts")

# run: accepted with a run of the text according to the recorded table, and
# not without one.
only_run=0
for f in "${files[@]}"; do
  name="$(basename "$f" .c)"
  if grep -q "^$name linux " "$repo/tests/aarch64-source.txt" &&
     ! grep -q "^$name linux refused" "$repo/tests/aarch64-source.txt" &&
     ! grep -qE "^$name: translated " "$verdicts"; then only_run=$((only_run + 1)); fi
done

echo "| $total programs | Linux | macOS |"
echo "|---|---|---|"
echo "| compiled by \`lcc-aarch64\`: \`Compiler.transf_c_program_correct\` from CompCert C to assembly | ${compiled[linux]} | ${compiled[macos]} |"
echo "| assembly text identical to upstream \`ccomp\` | $(reference linux) | $(reference macos) |"
echo "| same output and status in the emulator as a reference build | ${emulator[linux]} | ${emulator[macos]} |"
echo "| \`ExpandedCompiler.transf_c_program_correct\`: CompCert C to expanded assembly, static stack bound | $bounded | |"
echo "| \`ExpandedCompiler.compile_correct\`: the same with the premise \`FitsStack\` | $unbounded | |"
grep -vE ': covered, ' "$work/expanded" | sed 's/^[^:]*: //' | sort | uniq -c | while read -r n why; do
  echo "| not covered there: ${why#not covered: } | $n | |"
done
echo "| **raw text to the Linux process, strongest theorem**: the process does what the text does | $exact | |"
echo "| the same, or it stops at a \`malloc\` without room | $exact_heap | |"
echo "| no static stack bound: the same, or the beginning and a fault below the stack | $fault | |"
echo "| no static stack bound, with \`malloc\` | $fault_heap | |"
echo "| accepted only with a run of the text | $only_run | |"
sed -n 's/^[^:]*: refused: \([^:]*\).*$/\1/p' "$verdicts" | sort | uniq -c | while read -r n why; do
  echo "| refused by the check of: $why | $n | |"
done
echo
echo "Accepted from the raw text: $accepted of $total. Refused:"
sed -n 's/^\([^:]*\): refused: \(.*\) (status [0-9]*)$/  \1: \2/p' "$verdicts" | sort
echo
grep -E 'agree with gcc|with stacks of|undefined conversion' "$work/text.log"
bad=0
[ "$text_status" -eq 0 ] || { echo "a file from tests/aarch64-executable.sh differs from its text, see $work/text.log"; bad=1; }
for system in linux macos; do
  [ "${other[$system]}" = 0 ] || { echo "$system: differences from upstream"; grep -E ' (alone|messages|different)$' "$work/$system.results"; bad=1; }
  case "${emulator[$system]}" in *", 0 not"|"not run") ;; *) cat "$work/$system.emulator"; bad=1 ;; esac
done
exit "$bad"
