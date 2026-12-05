#!/usr/bin/env bash
# Upstream CompCert benchmark programs: LCC (`lake exe lcc`) against `ccomp`.
#
# For each program of the pinned CompCert-small-tests checkout (`test/c`,
# `test/raytracer`, `test/spass`, `test/compression`) every translation unit
# is compiled to assembly by `ccomp` and by `lcc` with the flags of that
# suite's own Makefile (`CCOMPFLAGS`/`CFLAGS`: `-stdlib ../../runtime`,
# `-fstruct-passing`, `-U__GNUC__`, the `-d*` dump options), each under
#
#     /usr/bin/time -f "%e %U %S %M"  (wall, user, system seconds, peak RSS KB)
#
# with a per-invocation `timeout`.  The reported compile time is user+system
# CPU seconds (the minimum over BENCH_REPEAT repetitions), which is far less
# sensitive to other load on the machine than wall-clock time; wall time is
# kept in results.tsv.  The assembly files are then assembled and
# linked by the same compiler driver with the Makefile's `LIBS`, plus
# `-L$RUNTIME` as tests/run.sh does, and both executables are run the way the
# suite's `make test` runs them.  Stdout and exit status of the two builds
# are compared with each other and, where the suite ships them, with the
# expected `Results/`.
#
# The suite directories are copied into a scratch tree (one copy per
# compiler) so that `#include "..."`, `Results/…`, `.depend`, input files and
# the Makefiles' literal `-stdlib ../../runtime` all resolve while the
# upstream checkout is never written to.  Only paths are passed to tools.
#
# Usage: tests/benchmarks/run-benchmarks.sh [SUITE|SUITE:PROGRAM ...]
#   SUITE is one of: c raytracer spass compression   (default: all four)
#   SUITE:PROGRAM restricts a suite to one program, e.g. c:fib compression:lzw
#
#   UPSTREAM_TEST_DIR  pinned checkout (default: ../test relative to the repo);
#                      CompCert-small-tests @ 3cee71da48df9585167d151076371ef3835bb82c
#   MAKEFILE_CONFIG    CompCert Makefile.config the suite Makefiles include
#                      (default: ../Makefile.config)
#   BENCH_REPEAT       repetitions of every compile and every run; the
#                      minimum CPU time is reported (default 1)
#   CCOMP              reference compiler (default: ../ccomp)
#   LCC                compiler under test (default: .lake/build/bin/lcc)
#   RUNTIME            CompCert runtime directory (default: ../runtime)
#   TIMEOUT            seconds per compiler invocation (default 600)
#   RUNTIMEOUT         seconds per executable run (default 120)
#   TIMEOUT_KILL_AFTER grace before SIGKILL (default 5)
#   BENCH_WORK         keep all artifacts in this (new or empty) directory;
#                      by default a temporary directory is used and deleted
#   BENCH_MD           also write the Markdown tables to this file
#   LCC_TIMINGS=1      pass `-timings` to lcc and keep its per-pass report
#                      next to the generated assembly (<file>.timings)
#
# Output: one row per translation unit on stdout (and results.tsv in the
# work directory), a per-program run-match summary with the CPU time of the
# generated executables, and the Markdown tables.
#
# Fail-closed rules.  Exit status 0 iff every selected program was built by
# both compilers, every run matched (exit status and stdout, ccomp vs lcc,
# plus the suite's expected results where it ships them) and at least one
# program was checked.  A translation unit that does not compile, a link
# failure, a timeout, a differing output, a selected program the suite does
# not have, or a suite Makefile that cannot be read is a failure (exit 1 or
# 2); nothing is skipped.  Assembly that differs from ccomp's is reported
# (column `asm`) but is not by itself a failure: tests/run.sh owns that
# comparison and its classification rules.
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
upstream_root="$(cd "$root/.." && pwd)"

SUITE_DIR="${UPSTREAM_TEST_DIR:-$upstream_root/test}"
CCOMP="${CCOMP:-$upstream_root/ccomp}"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
RUNTIME="${RUNTIME:-$upstream_root/runtime}"
MAKEFILE_CONFIG="${MAKEFILE_CONFIG:-$upstream_root/Makefile.config}"
BENCH_REPEAT="${BENCH_REPEAT:-1}"
TIMEOUT="${TIMEOUT:-600}"
RUNTIMEOUT="${RUNTIMEOUT:-120}"
TIMEOUT_KILL_AFTER="${TIMEOUT_KILL_AFTER:-5}"
LCC_TIMINGS="${LCC_TIMINGS:-0}"
export LC_ALL=C

fail() { echo "run-benchmarks: $*" >&2; exit 2; }

[ -x "$CCOMP" ] || fail "no ccomp at $CCOMP"
[ -x "$LCC" ] || fail "no lcc at $LCC (run: lake build lcc)"
[ -d "$SUITE_DIR/c" ] || fail "no upstream test checkout at $SUITE_DIR (git -C $upstream_root submodule update --init test)"
[ -r "$RUNTIME/libcompcert.a" ] || fail "no runtime library at $RUNTIME/libcompcert.a"
[ -r "$MAKEFILE_CONFIG" ] || fail "no Makefile.config at $MAKEFILE_CONFIG"
[[ "$BENCH_REPEAT" =~ ^[1-9][0-9]*$ ]] || fail "invalid BENCH_REPEAT: $BENCH_REPEAT"
for required in /usr/bin/time timeout make cmp diff awk python3; do
  command -v "$required" >/dev/null 2>&1 || fail "missing command: $required"
done
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$TIMEOUT" true >/dev/null 2>&1 || fail "invalid TIMEOUT"
timeout --kill-after="$TIMEOUT_KILL_AFTER" "$RUNTIMEOUT" true >/dev/null 2>&1 || fail "invalid RUNTIMEOUT"
CCOMP="$(realpath "$CCOMP")"; LCC="$(realpath "$LCC")"; RUNTIME="$(realpath "$RUNTIME")"
SUITE_DIR="$(realpath "$SUITE_DIR")"; MAKEFILE_CONFIG="$(realpath "$MAKEFILE_CONFIG")"

# ---------------------------------------------------------------- selection
all_suites=(c raytracer spass compression)
declare -A suite_selected=() suite_programs=()
if [ $# -eq 0 ]; then
  for s in "${all_suites[@]}"; do suite_selected[$s]=1; done
else
  for arg in "$@"; do
    s="${arg%%:*}"
    case " ${all_suites[*]} " in *" $s "*) ;; *) fail "unknown suite: $s (one of ${all_suites[*]})";; esac
    suite_selected[$s]=1
    if [ "$arg" != "$s" ]; then
      p="${arg#*:}"
      [[ "$p" =~ ^[A-Za-z0-9_.-]+$ ]] || fail "invalid program name: $p"
      suite_programs[$s]="${suite_programs[$s]:-} $p"
    fi
  done
fi

# ---------------------------------------------------------------- work tree
if [ -n "${BENCH_WORK:-}" ]; then
  work="$(realpath -m "$BENCH_WORK")"
  case "$work/" in "$SUITE_DIR/"*) fail "BENCH_WORK must be outside the upstream checkout";; esac
  if [ -e "$work" ]; then
    [ -d "$work" ] && [ -z "$(find "$work" -mindepth 1 -maxdepth 1 -print -quit)" ] ||
      fail "BENCH_WORK must be a new or empty directory: $work"
  else
    mkdir -p "$work"
  fi
  keep_work=1
else
  work="$(mktemp -d "${TMPDIR:-/tmp}/lcc-benchmarks.XXXXXX")"
  keep_work=0
fi
cleanup() { [ "$keep_work" -eq 1 ] || rm -rf "$work"; }
trap cleanup EXIT
ln -s "$RUNTIME" "$work/runtime"      # the Makefiles say `-stdlib ../../runtime`
ln -s "$MAKEFILE_CONFIG" "$work/Makefile.config"   # ... and `include ../../Makefile.config`
mkdir -p "$work/ref" "$work/new"
results="$work/results.tsv"
programs_tsv="$work/programs.tsv"
: > "$results"; : > "$programs_tsv"

# Read the variables of a suite Makefile without building anything.  Runs in
# the scratch copy (after copy_suite), where ../../Makefile.config resolves.
cat > "$work/manifest.mk" <<'MK'
.PHONY: lcc-benchmark-manifest
lcc-benchmark-manifest:
	@printf '%s\t%s\n' 'PROGS' '$(PROGS)' 'CCOMPFLAGS' '$(CCOMPFLAGS)' 'CFLAGS' '$(CFLAGS)' 'LIBS' '$(LIBS)' 'OBJS' '$(OBJS)' 'SRCS' '$(SRCS)' 'EXE' '$(EXE)' 'ARCODE_OBJS' '$(ARCODE_OBJS)' 'LZW_OBJS' '$(LZW_OBJS)' 'LZSS_OBJS' '$(LZSS_OBJS)'
MK
declare -A mk=()
read_makefile() {
  local suite="$1" key value
  mk=()
  env -i PATH="$PATH" MAKEFLAGS= MFLAGS= make --no-print-directory -rR \
      -C "$work/ref/$suite" -f Makefile -f "$work/manifest.mk" CCOMPOPTS= lcc-benchmark-manifest \
      > "$work/manifest.$suite.tsv" 2> "$work/manifest.$suite.err" ||
    fail "cannot read $suite/Makefile: $(head -c 300 "$work/manifest.$suite.err" | tr '\n' ' ')"
  while IFS=$'\t' read -r key value; do mk[$key]="$value"; done < "$work/manifest.$suite.tsv"
  for key in PROGS CCOMPFLAGS CFLAGS LIBS OBJS SRCS EXE; do : "${mk[$key]:=}"; done
}
need_mk() {   # SUITE KEY... : the suite cannot be run without these variables
  local suite="$1" key; shift
  for key in "$@"; do [ -n "${mk[$key]}" ] || fail "$suite/Makefile: empty $key"; done
}
# check_selection SUITE "AVAILABLE PROGRAMS": a requested program must exist.
check_selection() {
  local p
  for p in ${suite_programs[$1]:-}; do
    case " $2 " in *" $p "*) ;; *) fail "suite $1 has no program $p (has: $2)";; esac
  done
}

# ---------------------------------------------------------------- timing
# run_timed LIMIT DIR OUT ERR TIMEFILE CMD... : wall, user, system seconds and
# peak RSS (KB) of CMD (including the subprocesses it waits for) into
# TIMEFILE; status in $timed_status (124/137 = timeout).  time_fields then
# sets t_wall, t_cpu (user+system) and t_rss from TIMEFILE.
timed_status=0
run_timed() {
  local limit="$1" dir="$2" out="$3" err="$4" timefile="$5"; shift 5
  ( cd "$dir" && /usr/bin/time -f '%e %U %S %M' -o "$timefile" \
      timeout --kill-after="$TIMEOUT_KILL_AFTER" "$limit" "$@" ) >"$out" 2>"$err"
  timed_status=$?
}
t_wall=0; t_cpu=0; t_rss=0
time_fields() {   # last line: /usr/bin/time prefixes a failure with a message line
  read -r t_wall t_cpu t_rss < <(awk 'END{printf "%.2f %.2f %d\n", $1+0, $2+$3, $4+0}' "$1" 2>/dev/null) ||
    { t_wall=0; t_cpu=0; t_rss=0; }
}
# run_best LIMIT DIR OUT ERR TIMEFILE CMD... : run_timed BENCH_REPEAT times
# (stopping at the first failure); best_* hold the repetition of least CPU time.
best_wall=0; best_cpu=0; best_rss=0
run_best() {
  local i
  for ((i = 0; i < BENCH_REPEAT; i++)); do
    run_timed "$@"
    time_fields "$5"
    if [ "$i" -eq 0 ] || awk -v a="$t_cpu" -v b="$best_cpu" 'BEGIN{exit !(a<b)}'; then
      best_wall=$t_wall; best_cpu=$t_cpu; best_rss=$t_rss
    fi
    [ "$timed_status" -eq 0 ] || break
  done
}

status_word() {   # exit status -> short label
  case "$1" in 0) echo ok;; 124|137) echo TIMEOUT;; *) echo "exit=$1";; esac
}

lines_of() { wc -l < "$1"; }

total_rows=0; failed_compiles=0; failed_runs=0

# compile_unit SUITE PROGRAM UNIT(.c basename) FLAGS...
# Compiles ref/new copies to .s with both compilers, records one row.
compile_unit() {
  local suite="$1" program="$2" unit="$3"; shift 3
  local flags=("$@") base="${unit%.c}"
  local rdir="$work/ref/$suite" ndir="$work/new/$suite"
  local lines; lines="$(lines_of "$rdir/$unit")"
  [ -f "$rdir/$unit" ] || fail "$suite: no source file $unit"
  : > "$rdir/$base.s"; : > "$ndir/$base.s"      # a stale .s can never pass as output
  run_best "$TIMEOUT" "$rdir" "$rdir/$base.S.out" "$rdir/$base.S.err" "$rdir/$base.time" \
    "$CCOMP" "${flags[@]}" -S "$unit" -o "$base.s"
  local rst=$timed_status rwall=$best_wall rtime=$best_cpu rrss=$best_rss
  local lccflags=("${flags[@]}")
  [ "$LCC_TIMINGS" = 1 ] && lccflags=(-timings "${flags[@]}")
  run_best "$TIMEOUT" "$ndir" "$ndir/$base.S.out" "$ndir/$base.S.err" "$ndir/$base.time" \
    "$LCC" "${lccflags[@]}" -S "$unit" -o "$base.s"
  local nst=$timed_status nwall=$best_wall ntime=$best_cpu nrss=$best_rss
  [ "$LCC_TIMINGS" = 1 ] && cp "$ndir/$base.S.out" "$ndir/$base.timings" 2>/dev/null
  [ "$rst" -eq 0 ] && [ -s "$rdir/$base.s" ] || { rst=${rst/#0/1}; }
  [ "$nst" -eq 0 ] && [ -s "$ndir/$base.s" ] || { nst=${nst/#0/1}; }
  # CPU-time ratio with a 0.01 s floor on the reference (the clock's resolution).
  local ratio; ratio="$(awk -v a="$rtime" -v b="$ntime" 'BEGIN{ if (a<0.01) a=0.01; printf "%.1f", b/a }')"
  local rs ns; rs="$(status_word "$rst")"; ns="$(status_word "$nst")"
  local asm=n/a
  if [ "$rst" -eq 0 ] && [ "$nst" -eq 0 ]; then
    # Line 2 of the assembly quotes the command line, which has `-timings` in
    # it under LCC_TIMINGS=1; that comment is left out of the comparison.
    if cmp -s <(grep -v '^# Command line:' "$rdir/$base.s") \
              <(grep -v '^# Command line:' "$ndir/$base.s"); then asm=identical; else asm=differs; fi
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$suite" "$program" "$unit" "$lines" "$rtime" "$rrss" "$ntime" "$nrss" "$ratio" "$rs" "$ns" \
    "$asm" "$rwall" "$nwall" >> "$results"
  printf '%-12s %-12s %-16s %6s  ccomp %6ss %7sKB   lcc %7ss %8sKB  x%-6s %s/%s asm:%s\n' \
    "$suite" "$program" "$unit" "$lines" "$rtime" "$rrss" "$ntime" "$nrss" "$ratio" "$rs" "$ns" "$asm"
  total_rows=$((total_rows+1))
  if [ "$rst" -ne 0 ] || [ "$nst" -ne 0 ]; then failed_compiles=$((failed_compiles+1)); return 1; fi
  return 0
}

# link_program SUITE EXE "UNITS" FLAGS... -- LIBS...
link_program() {
  local suite="$1" exe="$2" units="$3"; shift 3
  local flags=() libs=() seen_sep=0 a
  for a in "$@"; do
    if [ "$a" = "--" ]; then seen_sep=1; continue; fi
    if [ $seen_sep -eq 0 ]; then flags+=("$a"); else libs+=("$a"); fi
  done
  local ok=1 which dir comp
  for which in ref new; do
    dir="$work/$which/$suite"; comp="$CCOMP"; [ "$which" = new ] && comp="$LCC"
    local sfiles=() u
    for u in $units; do sfiles+=("${u%.c}.s"); done
    run_timed "$TIMEOUT" "$dir" "$dir/$exe.L.out" "$dir/$exe.L.err" "$dir/$exe.L.time" \
      "$comp" "${flags[@]}" -o "$exe" "${sfiles[@]}" "-L$RUNTIME" "${libs[@]}"
    if [ $timed_status -ne 0 ] || [ ! -x "$dir/$exe" ]; then
      echo "  link $which/$suite/$exe FAILED (status $timed_status): $(head -c 300 "$dir/$exe.L.err" | tr '\n' ' ')"
      ok=0
    fi
  done
  [ $ok -eq 1 ]
}

# run_both SUITE TAG CMD... : run CMD in ref and new copies, compare status+stdout.
# Sets run_verdict (ok|STATUS a/b|STDOUT-DIFF|TIMEOUT...) and leaves
# $dir/$TAG.run.{out,err,status} behind.
run_verdict=""
declare -A run_cpu=([ref]=n/a [new]=n/a)
run_both() {
  local suite="$1" tag="$2"; shift 2
  local which dir
  declare -A st=()
  for which in ref new; do
    dir="$work/$which/$suite"
    run_best "$RUNTIMEOUT" "$dir" "$dir/$tag.run.out" "$dir/$tag.run.err" "$dir/$tag.run.time" "$@"
    st[$which]=$timed_status
    echo "${st[$which]}" > "$dir/$tag.run.status"
    run_cpu[$which]=$best_cpu
  done
  if [ "${st[ref]}" = 124 ] || [ "${st[ref]}" = 137 ]; then run_verdict="CCOMP-RUN-TIMEOUT"
  elif [ "${st[new]}" = 124 ] || [ "${st[new]}" = 137 ]; then run_verdict="LCC-RUN-TIMEOUT"
  elif [ "${st[ref]}" != "${st[new]}" ]; then run_verdict="STATUS ${st[ref]}/${st[new]}"
  elif ! cmp -s "$work/ref/$suite/$tag.run.out" "$work/new/$suite/$tag.run.out"; then run_verdict="STDOUT-DIFF (exit ${st[ref]})"
  else run_verdict="ok exit=${st[ref]}"
  fi
}

total_programs=0
record_program() {   # SUITE PROGRAM VERDICT EXPECTED NOTE
  local rc="${run_cpu[ref]}" nc="${run_cpu[new]}" bad=0
  case "$3" in BUILD-FAIL) rc=n/a; nc=n/a;; esac
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" "$5" "$rc" "$nc" >> "$programs_tsv"
  printf '  => %-12s run: %-24s expected: %-10s cpu ccomp %ss lcc %ss  %s\n' "$2" "$3" "$4" "$rc" "$nc" "$5"
  total_programs=$((total_programs+1))
  case "$3" in ok*) ;; *) bad=1;; esac
  case "$4" in match|n/a) ;; *) bad=1;; esac
  failed_runs=$((failed_runs+bad))
  run_cpu=([ref]=n/a [new]=n/a)
}

copy_suite() {
  local suite="$1"
  rm -rf "$work/ref/$suite" "$work/new/$suite"
  cp -r "$SUITE_DIR/$suite" "$work/ref/$suite"
  cp -r "$SUITE_DIR/$suite" "$work/new/$suite"
}

selected_program() {   # SUITE PROGRAM -> 0 if selected
  local list="${suite_programs[$1]:-}"
  [ -z "$list" ] && return 0
  case " $list " in *" $2 "*) return 0;; *) return 1;; esac
}

echo "ccomp: $CCOMP"; echo "lcc:   $LCC"; echo "suite: $SUITE_DIR"; echo "work:  $work"
echo "timeouts: compile ${TIMEOUT}s, run ${RUNTIMEOUT}s"
echo

# ================================================================ test/c
if [ -n "${suite_selected[c]:-}" ]; then
  copy_suite c
  read_makefile c; need_mk c PROGS CCOMPFLAGS
  check_selection c "${mk[PROGS]}"
  read -r -a cflags <<<"${mk[CCOMPFLAGS]}"
  read -r -a clibs <<<"${mk[LIBS]:-}"
  echo "== test/c  (flags: ${mk[CCOMPFLAGS]}; libs: ${mk[LIBS]:-})"
  for p in ${mk[PROGS]}; do
    selected_program c "$p" || continue
    if compile_unit c "$p" "$p.c" "${cflags[@]}" &&
       link_program c "$p.exe" "$p.c" "${cflags[@]}" -- "${clibs[@]}"; then
      run_both c "$p" "./$p.exe"
      expected=n/a
      if [ -f "$SUITE_DIR/c/Results/$p" ]; then
        if cmp -s "$work/new/c/$p.run.out" "$SUITE_DIR/c/Results/$p"; then expected=match; else expected=MISMATCH; fi
      fi
      record_program c "$p" "$run_verdict" "$expected" ""
    else
      record_program c "$p" "BUILD-FAIL" n/a "compile or link failed"
    fi
  done
  echo
fi

# ================================================================ test/raytracer
if [ -n "${suite_selected[raytracer]:-}" ]; then
  copy_suite raytracer
  read_makefile raytracer; need_mk raytracer OBJS CFLAGS
  check_selection raytracer render
  read -r -a rflags <<<"${mk[CFLAGS]}"
  read -r -a rlibs <<<"${mk[LIBS]:-}"
  echo "== test/raytracer  (flags: ${mk[CFLAGS]}; libs: ${mk[LIBS]:-})"
  units=""; build_ok=1
  for o in ${mk[OBJS]}; do
    u="${o%.o}.c"; units="$units $u"
    compile_unit raytracer render "$u" "${rflags[@]}" || build_ok=0
  done
  if [ $build_ok -eq 1 ] && link_program raytracer render "$units" "${rflags[@]}" -- "${rlibs[@]}"; then
    run_both raytracer render sh -c './render < kal.gml'
    expected=n/a
    if [ -f "$work/new/raytracer/kal.ppm" ]; then
      if cmp -s "$work/new/raytracer/kal.ppm" "$SUITE_DIR/raytracer/Results/kal.ppm"; then expected=match; else expected=MISMATCH; fi
      cmp -s "$work/new/raytracer/kal.ppm" "$work/ref/raytracer/kal.ppm" || run_verdict="$run_verdict PPM-DIFF"
    else
      expected=NO-OUTPUT
    fi
    record_program raytracer render "$run_verdict" "$expected" "kal.ppm vs Results/kal.ppm"
  else
    record_program raytracer render "BUILD-FAIL" n/a "compile or link failed"
  fi
  echo
fi

# ================================================================ test/spass
if [ -n "${suite_selected[spass]:-}" ]; then
  copy_suite spass
  read_makefile spass; need_mk spass SRCS CFLAGS
  check_selection spass spass
  read -r -a sflags <<<"${mk[CFLAGS]}"
  echo "== test/spass  (flags: ${mk[CFLAGS]}; libs: -lm)"
  build_ok=1
  for u in ${mk[SRCS]}; do
    compile_unit spass spass "$u" "${sflags[@]}" || build_ok=0
  done
  if [ $build_ok -eq 1 ] && link_program spass spass "${mk[SRCS]}" "${sflags[@]}" -- -lm; then
    run_both spass spass ./spass small_problem.dfg
    # SPASS prints its own CPU-time accounting; compare the rest exactly.
    if [ "${run_verdict%% *}" = "STDOUT-DIFF" ]; then
      strip_times() { grep -v -E 'SPASS spent|SPASS allocated|^[[:space:]]*[0-9]+:[0-9]+:[0-9]+\.[0-9]+' "$1"; }
      if cmp -s <(strip_times "$work/ref/spass/spass.run.out") <(strip_times "$work/new/spass/spass.run.out"); then
        run_verdict="ok (timing lines differ) exit=$(cat "$work/ref/spass/spass.run.status")"
      fi
    fi
    if grep -q 'Proof found' "$work/new/spass/spass.run.out"; then expected=match; else expected=NO-PROOF; fi
    record_program spass spass "$run_verdict" "$expected" "'Proof found' as make test"
  else
    record_program spass spass "BUILD-FAIL" n/a "compile or link failed"
  fi
  echo
fi

# ================================================================ test/compression
if [ -n "${suite_selected[compression]:-}" ]; then
  copy_suite compression
  read_makefile compression; need_mk compression EXE CFLAGS
  check_selection compression "${mk[EXE]}"
  read -r -a kflags <<<"${mk[CFLAGS]}"
  read -r -a klibs <<<"${mk[LIBS]:-}"
  echo "== test/compression  (flags: ${mk[CFLAGS]}; libs: ${mk[LIBS]:-})"
  testfile=/usr/share/dict/words
  [ -r "$testfile" ] || testfile="$SUITE_DIR/compression/lzssmain.c"
  declare -A unit_done=()
  for exe in ${mk[EXE]}; do
    selected_program compression "$exe" || continue
    objs_var="$(echo "$exe" | tr a-z A-Z)_OBJS"
    [ -n "${mk[$objs_var]:-}" ] || fail "compression/Makefile: empty $objs_var"
    units=""; build_ok=1
    for o in ${mk[$objs_var]}; do
      u="${o%.o}.c"; units="$units $u"
      if [ -z "${unit_done[$u]:-}" ]; then
        compile_unit compression "$exe" "$u" "${kflags[@]}" && unit_done[$u]=ok || unit_done[$u]=fail
      fi
      [ "${unit_done[$u]}" = ok ] || build_ok=0
    done
    if [ $build_ok -eq 1 ] && link_program compression "$exe" "$units" "${kflags[@]}" -- "${klibs[@]}"; then
      run_both compression "$exe" sh -c "./$exe -c -i $testfile -o $exe.compr && ./$exe -d -i $exe.compr -o $exe.expnd"
      expected=n/a
      if [ -f "$work/new/compression/$exe.expnd" ]; then
        if cmp -s "$work/new/compression/$exe.expnd" "$testfile"; then expected=match; else expected=MISMATCH; fi
      else
        expected=NO-OUTPUT
      fi
      cmp -s "$work/ref/compression/$exe.compr" "$work/new/compression/$exe.compr" || run_verdict="$run_verdict COMPR-DIFF"
      record_program compression "$exe" "$run_verdict" "$expected" "round trip of $(basename "$testfile")"
    else
      record_program compression "$exe" "BUILD-FAIL" n/a "compile or link failed"
    fi
  done
  echo
fi

# ================================================================ report
echo "programs: $total_programs   translation units: $total_rows   compile failures: $failed_compiles   failed programs: $failed_runs"
md="$work/Benchmarks-table.md"
{
  echo "Compile times are user+system CPU seconds (minimum of $BENCH_REPEAT); ratio uses a 0.01 s floor on ccomp."
  echo
  echo "| suite | program | file | lines | ccomp s | ccomp RSS MB | lcc s | lcc RSS MB | lcc/ccomp | asm vs ccomp | status |"
  echo "|---|---|---|---:|---:|---:|---:|---:|---:|---|---|"
  awk -F'\t' '{
      st = ($10 == "ok" && $11 == "ok") ? "ok" : ("ccomp " $10 ", lcc " $11);
      printf "| %s | %s | %s | %d | %.2f | %.0f | %.2f | %.0f | %s | %s | %s |\n",
        $1, $2, $3, $4, $5, $6/1024, $7, $8/1024, $9, $12, st }' "$results"
  echo
  echo "| suite | program | run (ccomp vs lcc) | expected results | run CPU s, ccomp build | run CPU s, lcc build | note |"
  echo "|---|---|---|---|---:|---:|---|"
  awk -F'\t' '{ printf "| %s | %s | %s | %s | %s | %s | %s |\n", $1, $2, $3, $4, $6, $7, $5 }' "$programs_tsv"
  echo
  echo "| suite | units | lines | asm identical | ccomp total s | lcc total s | ratio | max ccomp RSS MB | max lcc RSS MB |"
  echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|"
  awk -F'\t' '{ n[$1]++; l[$1]+=$4; a[$1]+=$5; b[$1]+=$7; if ($12=="identical") id[$1]++;
                if ($6>ra[$1]) ra[$1]=$6; if ($8>rb[$1]) rb[$1]=$8 }
       END { for (s in n) printf "| %s | %d | %d | %d | %.2f | %.2f | %.1f | %.0f | %.0f |\n",
                 s, n[s], l[s], id[s], a[s], b[s], (a[s]>0? b[s]/a[s] : 0), ra[s]/1024, rb[s]/1024 }' "$results" | sort
} > "$md"
[ -n "${BENCH_MD:-}" ] && cp "$md" "$BENCH_MD"
echo "results: $results"; echo "markdown: $md"
[ "$keep_work" -eq 1 ] && echo "artifacts kept in $work"
if [ "$total_programs" -eq 0 ]; then echo "run-benchmarks: no program was checked" >&2; exit 1; fi
if [ "$failed_compiles" -eq 0 ] && [ "$failed_runs" -eq 0 ]; then
  echo "PASS: $total_programs programs built by both compilers with matching runs"
else
  echo "FAIL: $failed_compiles translation units failed to compile, $failed_runs programs failed"
  exit 1
fi
