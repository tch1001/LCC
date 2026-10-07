#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
upstream="${COMPCERT_ROOT:-$root/..}"
upstream="$(cd "$upstream" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT

for binary in lcc clightgen; do
  [ -x "$root/.lake/build/bin/$binary" ] || {
    printf 'missing %s; run: lake build lcc clightgen\n' \
      "$root/.lake/build/bin/$binary" >&2
    exit 1
  }
done

stage="$work/staging root"
prefix="/opt/LCC Package"
installed="$stage$prefix"
"$root/tools/install.sh" \
  --destdir "$stage" --prefix "$prefix" --upstream "$upstream"

test -x "$installed/bin/lcc"
test -x "$installed/bin/clightgen"
test -r "$installed/lib/compcert/libcompcert.a"
test -r "$installed/lib/compcert/include/stddef.h"
test -r "$installed/share/compcert.ini"
test -r "$installed/share/lcc/LICENSE.CompCert"
test -r "$installed/share/lcc/install-manifest.sha256"
grep -Fxq 'stdlib_path=../lib/compcert' "$installed/share/compcert.ini"

if grep -R -a -F -l -- "$upstream" "$installed" > "$work/upstream-paths"; then
  printf '%s\n' 'installed payload contains an upstream checkout path:' >&2
  cat "$work/upstream-paths" >&2
  exit 1
fi

run_dir="$work/run elsewhere"
mkdir -p "$run_dir"
cat > "$run_dir/hello.c" <<'EOF'
#include <stddef.h>

int main(void) {
  size_t answer = 42;
  return (int) answer;
}
EOF

(
  cd "$run_dir"
  env -u COMPCERT_CONFIG "$installed/bin/lcc" -v hello.c -o hello \
    > compile.out 2> compile.err
  status=0
  ./hello || status=$?
  test "$status" -eq 42
  grep -F -- "-I$installed/bin/../share/../lib/compcert/include" compile.err
  grep -F -- "-L$installed/bin/../share/../lib/compcert" compile.err
  if grep -Fq -- "$upstream" compile.err; then
    printf '%s\n' 'compiler command used an upstream checkout path' >&2
    exit 1
  fi
  env -u COMPCERT_CONFIG "$installed/bin/clightgen" -clight \
    -o hello.v hello.c
  grep -Fq 'Definition prog : Clight.program :=' hello.v
)

cp "$installed/share/lcc/LICENSE.CompCert" "$work/license.original"
printf '\nlocal modification\n' >> "$installed/share/lcc/LICENSE.CompCert"
if "$root/tools/install.sh" --destdir "$stage" --prefix "$prefix" --uninstall \
    > "$work/uninstall.out" 2> "$work/uninstall.err"; then
  printf '%s\n' 'uninstall removed a locally modified file' >&2
  exit 1
fi
grep -Fq 'retaining locally modified file' "$work/uninstall.err"
test -f "$installed/share/lcc/LICENSE.CompCert"
test -f "$installed/share/lcc/install-manifest.sha256"
test -x "$installed/bin/lcc"
cp "$work/license.original" "$installed/share/lcc/LICENSE.CompCert"
"$root/tools/install.sh" --destdir "$stage" --prefix "$prefix" --uninstall
test ! -e "$installed/share/lcc/install-manifest.sha256"
test -z "$(find "$installed" -mindepth 1 -print -quit 2>/dev/null || true)"

conflict_stage="$work/conflict stage"
conflict_prefix="/usr/local"
mkdir -p "$conflict_stage$conflict_prefix/bin"
printf '%s\n' 'do not replace' > "$conflict_stage$conflict_prefix/bin/lcc"
if "$root/tools/install.sh" --destdir "$conflict_stage" --prefix "$conflict_prefix" \
    --upstream "$upstream" > "$work/conflict.out" 2> "$work/conflict.err"; then
  printf '%s\n' 'installer replaced an untracked file without --force' >&2
  exit 1
fi
grep -Fq 'refusing to replace untracked path' "$work/conflict.err"
grep -Fxq 'do not replace' "$conflict_stage$conflict_prefix/bin/lcc"

destdir_escape="$work/destdir escape"
destdir_outside="$work/destdir outside"
mkdir -p "$destdir_outside"
ln -s "$destdir_outside" "$destdir_escape"
if "$root/tools/install.sh" --destdir "$destdir_escape" --prefix /escape \
    --upstream "$upstream" > "$work/destdir-symlink.out" 2> "$work/destdir-symlink.err"; then
  printf '%s\n' 'installer followed a symlinked DESTDIR' >&2
  exit 1
fi
grep -Fq 'symbolic-link component' "$work/destdir-symlink.err"
test -z "$(find "$destdir_outside" -mindepth 1 -print -quit)"

prefix_stage="$work/prefix stage"
prefix_outside="$work/prefix outside"
mkdir -p "$prefix_stage/opt" "$prefix_outside"
ln -s "$prefix_outside" "$prefix_stage/opt/escape"
if "$root/tools/install.sh" --destdir "$prefix_stage" --prefix /opt/escape/lcc \
    --upstream "$upstream" --force \
    > "$work/prefix-symlink.out" 2> "$work/prefix-symlink.err"; then
  printf '%s\n' 'installer followed a symlinked prefix parent' >&2
  exit 1
fi
grep -Fq 'symbolic-link component' "$work/prefix-symlink.err"
test -z "$(find "$prefix_outside" -mindepth 1 -print -quit)"

hostile_stage="$work/hostile stage"
hostile_prefix="/opt/hostile"
hostile_installed="$hostile_stage$hostile_prefix"
"$root/tools/install.sh" --destdir "$hostile_stage" --prefix "$hostile_prefix" \
  --upstream "$upstream"
hostile_manifest="$hostile_installed/share/lcc/install-manifest.sha256"
cp "$hostile_manifest" "$work/hostile-manifest.original"
outside_victim="$work/outside-victim"
printf '%s\n' 'must survive' > "$outside_victim"
head -n 1 "$work/hostile-manifest.original" > "$hostile_manifest"
printf '%s  %s\n' "$(sha256sum "$outside_victim" | awk '{print $1}')" \
  '../../../outside-victim' >> "$hostile_manifest"
if "$root/tools/install.sh" --destdir "$hostile_stage" --prefix "$hostile_prefix" \
    --uninstall > "$work/hostile-manifest.out" 2> "$work/hostile-manifest.err"; then
  printf '%s\n' 'uninstaller accepted a traversing manifest path' >&2
  exit 1
fi
grep -Fq 'invalid or malformed manifest entry' "$work/hostile-manifest.err"
grep -Fxq 'must survive' "$outside_victim"
test -x "$hostile_installed/bin/clightgen"
test -x "$hostile_installed/bin/lcc"

cp "$work/hostile-manifest.original" "$hostile_manifest"
outside_runtime="$work/outside runtime"
mv "$hostile_installed/lib/compcert" "$outside_runtime"
ln -s "$outside_runtime" "$hostile_installed/lib/compcert"
if "$root/tools/install.sh" --destdir "$hostile_stage" --prefix "$hostile_prefix" \
    --uninstall > "$work/hostile-symlink.out" 2> "$work/hostile-symlink.err"; then
  printf '%s\n' 'uninstaller followed an installed-directory symlink' >&2
  exit 1
fi
grep -Fq 'symbolic-link component' "$work/hostile-symlink.err"
test -r "$outside_runtime/libcompcert.a"
test -x "$hostile_installed/bin/clightgen"
test -x "$hostile_installed/bin/lcc"

package_one="$work/package one.tar.gz"
package_two="$work/package two.tar.gz"
if "$root/tools/package.sh" --upstream "$upstream" \
    --output "$work/unaccepted.tar.gz" \
    > "$work/unaccepted.out" 2> "$work/unaccepted.err"; then
  printf '%s\n' 'packager did not require license acknowledgement' >&2
  exit 1
fi
grep -Fq -- '--accept-compcert-license' "$work/unaccepted.err"
for package in "$package_one" "$package_two"; do
  "$root/tools/package.sh" \
    --accept-compcert-license \
    --source-date-epoch 1700000000 \
    --upstream "$upstream" \
    --output "$package"
done
cmp "$package_one" "$package_two"
(
  cd "$work"
  sha256sum -c "$(basename "$package_one").sha256"
  sha256sum -c "$(basename "$package_two").sha256"
)

extract="$work/extracted package"
mkdir -p "$extract"
tar -xzf "$package_one" -C "$extract"
package_root="$extract/lcc-0.1.0-x86_64-linux"
test -x "$package_root/bin/lcc"
(
  cd "$run_dir"
  rm -f hello
  env -u COMPCERT_CONFIG "$package_root/bin/lcc" hello.c -o hello
  status=0
  ./hello || status=$?
  test "$status" -eq 42
)

printf '%s\n' 'install and package smoke checks passed'
