#!/usr/bin/env bash
# Compare the assembly text produced by the Lean backend (Stacking, Asmgen,
# expansion, branch relaxation, printer) with upstream CompCert, byte for byte.
# Both start from the Linear program that upstream computes for a C file.
#
#   tests/aarch64-compare.sh [linux|macos] [FILE.c ...]
#
# Needs the private compilers of tests/aarch64-upstream/build.sh.
set -uo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
up=${UPSTREAM:-$repo/.lake/upstream}
system=${1:-linux}; shift || true
files=("$@")
[ ${#files[@]} -gt 0 ] || files=("$repo"/tests/c/*.c "$repo"/tests/aarch64-upstream/c/*.c)
work=${WORK:-$repo/.lake/aarch64-compare/$system}
mkdir -p "$work"
rm -f "$work"/*.s "$work"/*.dump "$work"/*.diff
cc=$up/ccomp-$system
common=(-conf "$up/conf/$system.ini" -stdlib "$cc/runtime" -I "$cc/runtime/include"
  -fstruct-passing -fpacked-structs -finline-asm -DWAVE_LEVEL=2)
args=() names=() rejected=0
for f in "${files[@]}"; do
  n=$(basename "$f" .c)
  read -ra flags < <(sed -n 's,^// FLAGS: ,,p' "$f" | head -1)
  if LINEAR_DUMP="$work/$n.dump" "$cc/ccomp" "${common[@]}" ${flags[@]+"${flags[@]}"} ${EXTRA_FLAGS:-} \
      -S "$f" -o "$work/$n.s" 2>"$work/$n.log"; then
    args+=("$work/$n.dump" "$work/$n.lean.s"); names+=("$n")
  else
    echo "upstream rejects $n: $(tail -1 "$work/$n.log")"; rejected=$((rejected + 1))
  fi
done
cd "$repo"
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -Hs)"
${LEAN_JOB:-} lake env lean --tstack=4000000 --run tests/AArch64Compare.lean "$system" "${args[@]}"
same=0 differ=0
for n in "${names[@]}"; do
  if cmp -s "$work/$n.s" "$work/$n.lean.s"; then same=$((same + 1))
  else
    diff "$work/$n.s" "$work/$n.lean.s" >"$work/$n.diff" 2>&1
    echo "differs: $n ($(wc -l <"$work/$n.diff") diff lines)"; differ=$((differ + 1))
  fi
done
echo "$system: $same identical, $differ different, $rejected rejected by upstream"
[ "$differ" = 0 ]
