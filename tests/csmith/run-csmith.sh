#!/usr/bin/env bash
# Differential Csmith campaign: LCC (`lcc`) against CompCert 3.17 (`ccomp`)
# and gcc -O0.
#
# For every seed N in FIRST..LAST:
#   1. csmith --seed N $CSMITH_OPTS > u.c                     (reproducible)
#   2. gcc -O0 -w -I$CSMITH_INC u.c, run                      (second oracle)
#   3. ccomp -w $FLAGS -I$CSMITH_INC -S u.c; ccomp u.s -o u.exe -L$RUNTIME; run
#   4. lcc   (identical arguments, in its own directory, so the
#      `# Command line:` banners agree); lcc u.s -o u.exe -L$RUNTIME; run
#   5. compare `checksum = ...` line and exit status lcc vs ccomp (verdict),
#      ccomp vs gcc (oracle sanity), and the two `.s` files (secondary signal).
#
# Every compile is limited to $CTIMEOUT s, every run to $RTIMEOUT s.
# Programs that ccomp rejects, or whose ccomp/gcc run does not finish, are
# kept out of the LCC verdict (classes CCOMP-*, GCC-*).
#
# Classes (column 2 of the results table):
#   PASS               same checksum and exit status as ccomp
#   LCC-REJECT         lcc -S exits non-zero with a diagnostic
#   LCC-CRASH          lcc -S killed by a signal / uncaught exception
#   LCC-PANIC          lcc printed a Lean PANIC (even if it went on)
#   LCC-TIMEOUT        lcc -S exceeded $CTIMEOUT s
#   LCC-LINK-FAIL      lcc's assembly does not assemble/link
#   LCC-RUN-TIMEOUT    lcc binary exceeded $RTIMEOUT s (ccomp's did not)
#   LCC-RUN-CRASH      lcc binary killed by a signal (ccomp's was not)
#   WRONG-CHECKSUM     output or exit status differs from ccomp
#   CCOMP-REJECT / CCOMP-TIMEOUT / CCOMP-LINK-FAIL / CCOMP-RUN-TIMEOUT /
#   CCOMP-RUN-CRASH / CCOMP-NO-CHECKSUM / GCC-FAIL / GCC-RUN-TIMEOUT /
#   GEN-FAIL           excluded: never counted as a pass, reported separately
# The exit status is 0 only if every requested seed produced a row, at least
# one program was judged, and every judged program is a PASS.
# Column 3 (ASM) compares ccomp -S and lcc -S: identical, string-labels
# (only __stringlit permutation/renaming, tests/assembly-normalize.py),
# registers (identical modulo register names), or DIFF(n) (n differing
# lines after whitespace+register normalisation).  Column 4 is REF: `agree`
# when ccomp and gcc print the same checksum, else `ccomp!=gcc`.
#
# Every non-PASS LCC-verdict program (and every PASS whose ASM is DIFF when
# KEEP_ASM_DIFF=1) is saved as tests/csmith/failures/seed-N$SUFFIX.c with a
# reproduction header.
#
# Usage: tests/csmith/run-csmith.sh [-j JOBS] FIRST [LAST]
#        SEEDS="2 3 7" tests/csmith/run-csmith.sh [-j JOBS] 0     (explicit list)
# Environment:
#   CSMITH       csmith binary          (default ~/.local/csmith/usr/bin/csmith)
#   CSMITH_INC   csmith include dir     (default ~/.local/csmith/usr/include/csmith)
#   CSMITH_OPTS  generator options      (default: none = Csmith defaults)
#   FLAGS        ccomp/lcc options      (default: -fstruct-passing -fpacked-structs)
#   SUFFIX       failure-file suffix for non-default profiles (default empty)
#   CCOMP, LCC, RUNTIME, GCC            compilers and CompCert runtime
#   CTIMEOUT=60  RTIMEOUT=10            limits in seconds
#   FAILDIR      where failing programs are saved (default tests/csmith/failures)
#   WORK         scratch directory (default: mktemp -d); kept for inspection
#   RESULTS      results table (default tests/csmith/results/FIRST-LAST$SUFFIX.tsv)
#   KEEP_ASM_DIFF=1  also save PASS programs whose assembly differs
set -u

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"

CSMITH="${CSMITH:-$HOME/.local/csmith/usr/bin/csmith}"
CSMITH_INC="${CSMITH_INC:-$HOME/.local/csmith/usr/include/csmith}"
CSMITH_OPTS="${CSMITH_OPTS:-}"
FLAGS="${FLAGS:--fstruct-passing -fpacked-structs}"
SUFFIX="${SUFFIX:-}"
CCOMP="${CCOMP:-$root/../ccomp}"
LCC="${LCC:-$root/.lake/build/bin/lcc}"
RUNTIME="${RUNTIME:-$root/../runtime}"
GCC="${GCC:-gcc}"
CTIMEOUT="${CTIMEOUT:-60}"
RTIMEOUT="${RTIMEOUT:-10}"
KEEP_ASM_DIFF="${KEEP_ASM_DIFF:-0}"
NORMALIZER="$root/tests/assembly-normalize.py"
FAILDIR="${FAILDIR:-$here/failures}"
export CSMITH CSMITH_INC CSMITH_OPTS FLAGS SUFFIX CCOMP LCC RUNTIME GCC \
       CTIMEOUT RTIMEOUT KEEP_ASM_DIFF NORMALIZER FAILDIR

# ---------------------------------------------------------------------------
# One seed.  Prints one TSV line: seed class asm ref note
# ---------------------------------------------------------------------------
if [ "${1:-}" = "--one" ]; then
  seed="$2"; dir="$WORK/$seed"
  rm -rf "$dir"; mkdir -p "$dir/gcc" "$dir/ref" "$dir/new"
  read -r -a flags <<<"$FLAGS"
  read -r -a gopts <<<"$CSMITH_OPTS"
  common=(-w "${flags[@]}" "-I$CSMITH_INC")

  # timed LIMIT DIR OUT ERR CMD...  -> sets st (exit code) and kind
  # (exit|signal|timeout)
  timed() {
    local lim="$1" d="$2" o="$3" e="$4"; shift 4
    ( cd "$d" && exec timeout -k 5 "$lim" "$@" ) >"$o" 2>"$e"
    st=$?
    if [ $st -eq 124 ] || [ $st -eq 137 ]; then kind=timeout
    elif [ $st -gt 128 ]; then kind=signal; st=$((st-128))
    else kind=exit; fi
  }
  checksum() { grep -m1 '^checksum = ' "$1" 2>/dev/null || echo "(none)"; }
  emit() {  # class asm ref note
    printf '%s\t%s\t%s\t%s\t%s\n' "$seed" "$1" "$2" "$3" "$4"
    case "$1" in
      PASS|CCOMP-*|GCC-*|GEN-FAIL) [ "$1" = PASS ] && [ "$KEEP_ASM_DIFF" = 1 ] && \
          case "$2" in DIFF*) save "$1" "$2" "$4";; esac ;;
      *) save "$1" "$2" "$4" ;;
    esac
    exit 0
  }
  save() {
    mkdir -p "$FAILDIR"
    local f="$FAILDIR/seed-$seed$SUFFIX.c"
    {
      echo "/* LCC Csmith campaign: class=$1 asm=$2"
      echo " * note: $3"
      echo " * regenerate: csmith --seed $seed $CSMITH_OPTS   (csmith 2.3.0, git 30dccd7)"
      echo " * reproduce : SUFFIX='$SUFFIX' CSMITH_OPTS='$CSMITH_OPTS' FLAGS='$FLAGS' tests/csmith/run-csmith.sh $seed"
      echo " *   or      : ccomp -w $FLAGS -I<csmith-inc> u.c -o u.ccomp -L<runtime>; lcc (same) -o u.lcc; diff <(./u.ccomp) <(./u.lcc)"
      echo " */"
      cat "$dir/u.c"
    } >"$f"
  }

  timeout -k 5 "$CTIMEOUT" "$CSMITH" --seed "$seed" "${gopts[@]}" -o "$dir/u.c" >"$dir/gen.out" 2>&1 \
    || emit GEN-FAIL - - "csmith failed or exceeded ${CTIMEOUT}s"
  grep -q 'platform_main_end' "$dir/u.c" 2>/dev/null || emit GEN-FAIL - - "csmith output is incomplete (no platform_main_end)"
  cp "$dir/u.c" "$dir/gcc/u.c"; cp "$dir/u.c" "$dir/ref/u.c"; cp "$dir/u.c" "$dir/new/u.c"

  # --- gcc oracle -------------------------------------------------------
  timed "$CTIMEOUT" "$dir/gcc" "$dir/gcc/C.out" "$dir/gcc/C.err" \
    "$GCC" -O0 -w "-I$CSMITH_INC" u.c -o u.exe
  [ $kind = exit ] && [ $st -eq 0 ] || emit GCC-FAIL - - "gcc $kind $st"
  timed "$RTIMEOUT" "$dir/gcc" "$dir/gcc/run.out" "$dir/gcc/run.err" ./u.exe
  gcc_kind=$kind; gcc_st=$st
  gcc_sum="$(checksum "$dir/gcc/run.out")"

  # --- ccomp ------------------------------------------------------------
  timed "$CTIMEOUT" "$dir/ref" "$dir/ref/S.out" "$dir/ref/S.err" \
    "$CCOMP" "${common[@]}" -S u.c
  [ $kind = timeout ] && emit CCOMP-TIMEOUT - - "ccomp -S > ${CTIMEOUT}s"
  { [ $kind = exit ] && [ $st -eq 0 ] && [ -f "$dir/ref/u.s" ]; } || \
    emit CCOMP-REJECT - - "$(head -c 200 "$dir/ref/S.err" | tr '\n\t' '  ')"
  timed "$CTIMEOUT" "$dir/ref" "$dir/ref/L.out" "$dir/ref/L.err" \
    "$CCOMP" u.s -o u.exe "-L$RUNTIME"
  { [ $kind = exit ] && [ $st -eq 0 ]; } || emit CCOMP-LINK-FAIL - - "$(head -c 200 "$dir/ref/L.err" | tr '\n\t' '  ')"
  timed "$RTIMEOUT" "$dir/ref" "$dir/ref/run.out" "$dir/ref/run.err" ./u.exe
  ref_kind=$kind; ref_st=$st
  ref_sum="$(checksum "$dir/ref/run.out")"
  if [ "$gcc_kind" = timeout ] && [ "$ref_kind" = timeout ]; then
    emit GCC-RUN-TIMEOUT - - "gcc and ccomp binaries both exceed ${RTIMEOUT}s"
  fi
  [ "$ref_kind" = timeout ] && emit CCOMP-RUN-TIMEOUT - - "ccomp binary > ${RTIMEOUT}s (gcc: $gcc_kind)"
  [ "$ref_kind" = signal ] && emit CCOMP-RUN-CRASH - - "ccomp binary signal $ref_st"
  { [ "$ref_st" -eq 0 ] && [ "$ref_sum" != "(none)" ]; } || \
    emit CCOMP-NO-CHECKSUM - - "ccomp binary exit $ref_st, checksum $ref_sum"
  if [ "$gcc_kind/$gcc_st/$gcc_sum" = "$ref_kind/$ref_st/$ref_sum" ]; then ref=agree
  else ref="ccomp!=gcc"; fi

  # --- lcc --------------------------------------------------------------
  timed "$CTIMEOUT" "$dir/new" "$dir/new/S.out" "$dir/new/S.err" \
    "$LCC" "${common[@]}" -S u.c
  [ $kind = timeout ] && emit LCC-TIMEOUT - "$ref" "lcc -S > ${CTIMEOUT}s"
  [ $kind = signal ] && emit LCC-CRASH - "$ref" "lcc -S signal $st: $(tail -c 200 "$dir/new/S.err" | tr '\n\t' '  ')"
  if [ $st -ne 0 ] || [ ! -f "$dir/new/u.s" ]; then
    if grep -qiE 'uncaught exception|INTERNAL PANIC|stack overflow|Internal error' "$dir/new/S.err" "$dir/new/S.out"; then
      emit LCC-CRASH - "$ref" "$(head -c 200 "$dir/new/S.err" | tr '\n\t' '  ')"
    fi
    emit LCC-REJECT - "$ref" "$(head -c 200 "$dir/new/S.err" | tr '\n\t' '  ')"
  fi
  panic=0; grep -q 'PANIC' "$dir/new/S.err" "$dir/new/S.out" && panic=1

  # --- assembly comparison (secondary signal) ----------------------------
  norm()  { sed -e 's/[[:space:]][[:space:]]*/ /g' -e 's/^[[:space:]]*//' "$1"; }
  normr() { sed -e 's/[[:space:]][[:space:]]*/ /g' -e 's/^[[:space:]]*//' \
                -e 's/%[a-z0-9]*/%R/g' "$1"; }
  if cmp -s "$dir/ref/u.s" "$dir/new/u.s"; then asm=identical
  elif python3 -B "$NORMALIZER" "$dir/ref/u.s" "$dir/new/u.s" >/dev/null 2>&1; then asm=string-labels
  elif cmp -s <(normr "$dir/ref/u.s") <(normr "$dir/new/u.s"); then asm=registers
  else asm="DIFF($(diff <(normr "$dir/ref/u.s") <(normr "$dir/new/u.s") | grep -c '^[<>]'))"
  fi

  [ $panic = 1 ] && emit LCC-PANIC "$asm" "$ref" "$(grep -m1 PANIC "$dir/new/S.err" "$dir/new/S.out" | head -c 200)"

  timed "$CTIMEOUT" "$dir/new" "$dir/new/L.out" "$dir/new/L.err" \
    "$LCC" u.s -o u.exe "-L$RUNTIME"
  { [ $kind = exit ] && [ $st -eq 0 ] && [ -x "$dir/new/u.exe" ]; } || \
    emit LCC-LINK-FAIL "$asm" "$ref" "$(head -c 200 "$dir/new/L.err" | tr '\n\t' '  ')"
  timed "$RTIMEOUT" "$dir/new" "$dir/new/run.out" "$dir/new/run.err" ./u.exe
  new_kind=$kind; new_st=$st
  new_sum="$(checksum "$dir/new/run.out")"
  [ "$new_kind" = timeout ] && emit LCC-RUN-TIMEOUT "$asm" "$ref" "lcc binary > ${RTIMEOUT}s"
  [ "$new_kind" = signal ] && emit LCC-RUN-CRASH "$asm" "$ref" "lcc binary signal $new_st"
  if [ "$new_st/$new_sum" != "$ref_st/$ref_sum" ] || ! cmp -s "$dir/ref/run.out" "$dir/new/run.out"; then
    emit WRONG-CHECKSUM "$asm" "$ref" "ccomp: $ref_sum (exit $ref_st); lcc: $new_sum (exit $new_st)"
  fi
  # keep the work directory small: binaries are reproducible
  rm -f "$dir/gcc/u.exe" "$dir/ref/u.exe" "$dir/new/u.exe"
  emit PASS "$asm" "$ref" "$ref_sum"
fi

# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------
JOBS="${JOBS:-8}"
if [ "${1:-}" = "-j" ]; then JOBS="$2"; shift 2; fi
[ $# -ge 1 ] || { sed -n '2,/^set -u/p' "$0" | sed 's/^# \{0,1\}//'; exit 2; }
FIRST="$1"; LAST="${2:-$1}"
for tool in "$CSMITH" "$CCOMP" "$LCC"; do
  [ -x "$tool" ] || { echo "missing executable: $tool" >&2; exit 1; }
done
command -v "$GCC" >/dev/null || { echo "missing executable: $GCC" >&2; exit 1; }
[ -r "$RUNTIME/libcompcert.a" ] || { echo "no libcompcert.a in $RUNTIME" >&2; exit 1; }
[ -r "$CSMITH_INC/csmith.h" ] || { echo "no csmith.h in $CSMITH_INC" >&2; exit 1; }
WORK="${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/lcc-csmith.XXXXXX")}"
mkdir -p "$WORK"; export WORK
RESULTS="${RESULTS:-$here/results/$FIRST-$LAST$SUFFIX.tsv}"
mkdir -p "$(dirname "$RESULTS")"

{
  echo "# csmith $("$CSMITH" --version | head -1) opts='$CSMITH_OPTS' flags='$FLAGS' seeds $FIRST..$LAST"
  printf 'seed\tclass\tasm\tref\tnote\n'
} >"$RESULTS"
if [ -n "${SEEDS:-}" ]; then seeds="$(printf '%s\n' $SEEDS)"; else seeds="$(seq "$FIRST" "$LAST")"; fi
printf '%s\n' "$seeds" | xargs -P "$JOBS" -I{} bash "$0" --one {} >>"$RESULTS"

# summary
body() { grep -v '^#' "$RESULTS" | tail -n +2; }
total=$(body | wc -l)
echo "results: $RESULTS   work: $WORK"
echo "programs: $total"
echo "--- class ---"; body | cut -f2 | sort | uniq -c | sort -rn
echo "--- asm (lcc verdict programs) ---"
body | awk -F'\t' '$2 !~ /^(CCOMP|GCC|GEN)/ {a=$3; sub(/\(.*/, "", a); print a}' | sort | uniq -c | sort -rn
echo "--- ref (ccomp vs gcc) ---"
body | awk -F'\t' '$4 != "-" {print $4}' | sort | uniq -c | sort -rn
body | awk -F'\t' '$2 != "PASS" && $2 !~ /^(CCOMP|GCC|GEN)/' | sort -n

# Fail closed.  Every requested seed must have exactly one well-formed row
# (a worker that died without reporting is a failure, not a pass); excluded
# programs (oracle or generator trouble) are counted separately and never as
# passes; the exit status is 0 only if every judged program is a PASS and at
# least one program was judged.
want=$(printf '%s\n' "$seeds" | sort -u | wc -l)
missing=$(comm -23 <(printf '%s\n' "$seeds" | sort -u) \
                   <(body | awk -F'\t' 'NF == 5 && $2 != "" {print $1}' | sort -u))
nmissing=$(printf '%s' "$missing" | grep -c . || true)
npass=$(body | awk -F'\t' '$2 == "PASS"' | wc -l)
nexcl=$(body | awk -F'\t' '$2 ~ /^(CCOMP|GCC|GEN)/' | wc -l)
nfail=$(body | awk -F'\t' '$2 != "PASS" && $2 !~ /^(CCOMP|GCC|GEN)/' | wc -l)
echo "--- verdict ---"
echo "requested $want   judged $((npass + nfail))   pass $npass   fail $nfail   excluded $nexcl   unreported $nmissing"
[ "$nmissing" -eq 0 ] || echo "UNREPORTED seeds (counted as failures): $(echo $missing)"
[ "$total" -eq "$((want - nmissing))" ] || echo "WARNING: $total rows for $want seeds (duplicate or malformed rows)"
if [ "$nfail" -eq 0 ] && [ "$nmissing" -eq 0 ] && [ "$npass" -gt 0 ] && \
   [ "$total" -eq "$want" ]; then exit 0; else exit 1; fi
