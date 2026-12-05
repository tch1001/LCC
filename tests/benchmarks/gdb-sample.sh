#!/usr/bin/env bash
# Poor man's sampling profiler for `lcc` on hosts where `perf` is not
# permitted (perf_event_paranoid=4) and ptrace attach is restricted
# (yama ptrace_scope=1): run the command under gdb, send the inferior
# SIGINT every INTERVAL seconds, record a backtrace at each stop, continue.
# The inferior is found as gdb's direct child (`pgrep -P`), so the pattern
# problems of a command-line match (the script's own subshell, gcc -E, …)
# do not arise.
#
# Usage: tests/benchmarks/gdb-sample.sh OUT INTERVAL COUNT -- CMD ARGS...
#   OUT       file receiving gdb's output (one "=== sample N ===" + bt each)
#   INTERVAL  seconds between samples (fractional allowed)
#   COUNT     number of samples
# Afterwards, to rank the innermost frames / all frames:
#   awk '/^=== sample/{s=1} s&&/^#0/{print; s=0}' OUT | sed -E 's/^#0 +(0x[0-9a-f]+ in )?//; s/ \(.*//' | sort | uniq -c | sort -rn
#   grep '^#' OUT | sed -E 's/^#[0-9]+ +(0x[0-9a-f]+ in )?//; s/ \(.*//' | sort | uniq -c | sort -rn
set -u
out="$1"; interval="$2"; count="$3"; shift 3
[ "${1:-}" = "--" ] && shift
exargs=(-ex 'set pagination off' -ex 'set confirm off' -ex 'set startup-with-shell off'
        -ex 'handle SIGINT stop print nopass' -ex run)
for ((i = 0; i < count; i++)); do
  exargs+=(-ex "echo === sample $i ===\\n" -ex 'thread apply all bt 80' -ex continue)
done
gdb -q -batch "${exargs[@]}" --args "$@" > "$out" 2>&1 &
gdbpid=$!
for ((i = 0; i < count; i++)); do
  sleep "$interval"
  kill -0 "$gdbpid" 2>/dev/null || break
  pid="$(pgrep -P "$gdbpid" | head -1 || true)"
  [ -n "$pid" ] || continue
  kill -INT "$pid" 2>/dev/null || break
done
wait "$gdbpid"
status=$?
echo "samples recorded: $(grep -c '^#0' "$out")  (gdb exit $status)"
