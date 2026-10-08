#!/usr/bin/env bash
set -euo pipefail

if [ "${1:-}" = --help ]; then
  cat <<'EOF'
Usage: tools/build.sh [Lake build arguments...]

Builds each generated Parser_v_ dependency leaf sequentially. Modules importing
other Parser_v_ modules are left for the final build. Then builds LCC lcc
clightgen by default, or forwards the supplied arguments to lake build.

Environment:
  LAKE                    Lake executable (default: lake from PATH)
  LEAN_NUM_THREADS        positive decimal thread count (default: 2)
  LCC_BUILD_MEMORY_KIB    per-process virtual-memory limit in KiB
                         (default: 41943040, 40 GiB; not an RSS/host limit)
  LCC_RELEASE_BUILD_LOCK  shared lock (default: /tmp/lcc-wave134-build.lock)
  LCC_BUILD_INVENTORY     optional file for the ordered priming target inventory

The wrapper owns the lock for the entire build; do not wrap it in another flock
on the same lock. Existing Lake dependency checks remain in effect.
EOF
  exit 0
fi

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
build_lock="${LCC_RELEASE_BUILD_LOCK:-/tmp/lcc-wave134-build.lock}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS-2}"
export LCC_BUILD_MEMORY_KIB="${LCC_BUILD_MEMORY_KIB-41943040}"
if [[ ! "$LEAN_NUM_THREADS" =~ ^[1-9][0-9]*$ ]]; then
  printf 'LEAN_NUM_THREADS must be a positive decimal integer: %q\n' "$LEAN_NUM_THREADS" >&2
  exit 2
fi
if [[ ! "$LCC_BUILD_MEMORY_KIB" =~ ^[1-9][0-9]*$ ]]; then
  printf 'LCC_BUILD_MEMORY_KIB must be a positive decimal integer: %q\n' "$LCC_BUILD_MEMORY_KIB" >&2
  exit 2
fi
test "$LCC_BUILD_MEMORY_KIB" -gt 0
inherited_memory_limit="$(ulimit -S -v)"
if [ "$inherited_memory_limit" = unlimited ] ||
    [ "$LCC_BUILD_MEMORY_KIB" -lt "$inherited_memory_limit" ]; then
  ulimit -S -v "$LCC_BUILD_MEMORY_KIB"
fi
memory_limit_kib="$(ulimit -S -v)"

lake_bin="$(type -P "${LAKE:-lake}")" || {
  printf 'Lake executable unavailable: %s\n' "${LAKE:-lake}" >&2
  exit 1
}
test -f "$lake_bin" && test -x "$lake_bin"
lake_bin="$(realpath "$lake_bin")"
command -v flock >/dev/null

export LC_ALL=C
printf 'Waiting for build lock: %s\n' "$build_lock"
exec 8>"$build_lock"
flock 8
validator_inventory="$(python3 - "$root" <<'PY'
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1])
module_pattern = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:[.][A-Za-z_][A-Za-z_0-9']*)+")
token_pattern = re.compile(r"/-|-/|--|[A-Za-z_][A-Za-z_0-9'.]*|[^\s]")

def header_tokens(source):
    depth = 0
    contents = source.read_text(encoding="utf-8")
    position = 0
    while match := token_pattern.search(contents, position):
        position = match.end()
        token = match.group()
        if depth:
            if token == "/-":
                depth += 1
            elif token == "-/":
                depth -= 1
        elif token == "/-":
            depth = 1
        elif token == "--":
            newline = contents.find("\n", position)
            position = len(contents) if newline == -1 else newline + 1
        else:
            yield token
    if depth:
        raise ValueError(f"unterminated header comment: {source}")

dependencies = {}
for source in sorted((root / "LCC/Cparser").glob("Parser_v_*.lean")):
    module = ".".join(source.relative_to(root).with_suffix("").parts)
    tokens = iter(header_tokens(source))
    token = next(tokens, None)
    if token == "prelude":
        token = next(tokens, None)
    imports = []
    while token == "import":
        token = next(tokens, None)
        if token is None or not module_pattern.fullmatch(token):
            raise ValueError(f"unsupported generated import header: {source}")
        while token is not None and module_pattern.fullmatch(token):
            imports.append(token)
            token = next(tokens, None)
    if not imports or token not in {None, "set_option", "namespace"}:
        raise ValueError(f"unsupported generated module header: {source}")
    dependencies[module] = {name for name in imports if name.startswith("LCC.Cparser.Parser_v_")}

for module, imports in dependencies.items():
    missing = imports - dependencies.keys()
    if missing:
        raise ValueError(f"{module} imports missing validators: {sorted(missing)}")
visited = set()
active = set()
def check_acyclic(module):
    if module in active:
        raise ValueError(f"cyclic generated validator imports: {module}")
    if module not in visited:
        active.add(module)
        for dependency in dependencies[module]:
            check_acyclic(dependency)
        active.remove(module)
        visited.add(module)
for module in dependencies:
    check_acyclic(module)
leaves = [module for module, imports in dependencies.items() if not imports]
if not leaves:
    raise ValueError("no generated parser validator leaves found")
print("\n".join(leaves))
PY
)"
mapfile -t validator_targets <<< "$validator_inventory"
printf 'LEAN_NUM_THREADS=%s\nparser_validator_count=%s\n' \
  "$LEAN_NUM_THREADS" "${#validator_targets[@]}"
printf 'virtual_memory_limit_kib=%s (per process)\n' "$memory_limit_kib"
printf 'parser_validator=%s\n' "${validator_targets[@]}"
if [ -n "${LCC_BUILD_INVENTORY:-}" ]; then
  printf '%s\n' "${validator_targets[@]}" > "$LCC_BUILD_INVENTORY"
fi

cd "$root"
for target in "${validator_targets[@]}"; do
  printf '\nPriming parser validator: %s\n' "$target"
  "$lake_bin" build "$target"
done
if [ "$#" -eq 0 ]; then
  set -- LCC lcc clightgen
fi
printf '\nFinal Lake build:'
printf ' %q' "$@"
printf '\n'
"$lake_bin" build "$@"
