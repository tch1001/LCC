#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/.." && pwd)"

prefix="${PREFIX:-/usr/local}"
destdir="${DESTDIR:-}"
upstream="${COMPCERT_ROOT:-$repo_root/..}"
force=0
strip_binaries=0
uninstall=0

usage() {
  cat <<'EOF'
Usage: tools/install.sh [options]

Install the already-built x86-64 Linux lcc distribution without downloads.

Options:
  --prefix PATH       Installation prefix (default: PREFIX or /usr/local)
  --destdir PATH      Staging root prepended to prefix (default: DESTDIR)
  --upstream PATH     Existing CompCert checkout (default: COMPCERT_ROOT or ..)
  --strip             Strip installed executables
  --force             Replace conflicting or locally modified installed files
  --uninstall         Remove an installation using its checksum manifest
  -h, --help          Show this help

The CompCert-derived executables are subject to the license in the upstream
checkout. The runtime library and headers are copied from that checkout; no
CompCert source files are installed. This script grants no license rights.
EOF
}

die() {
  printf 'install.sh: %s\n' "$*" >&2
  exit 1
}

need_argument() {
  [ "$#" -ge 2 ] || die "missing argument for $1"
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --prefix)
      need_argument "$@"
      prefix="$2"
      shift 2
      ;;
    --destdir)
      need_argument "$@"
      destdir="$2"
      shift 2
      ;;
    --upstream)
      need_argument "$@"
      upstream="$2"
      shift 2
      ;;
    --strip)
      strip_binaries=1
      shift
      ;;
    --force)
      force=1
      shift
      ;;
    --uninstall)
      uninstall=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option: $1"
      ;;
  esac
done

case "$prefix" in
  /*) ;;
  *) die "prefix must be an absolute path: $prefix" ;;
esac

case "/$prefix/" in
  */../*|*/./*) die "prefix must not contain '.' or '..' components: $prefix" ;;
esac

case "$prefix$destdir" in
  *$'\n'*) die "prefix and destdir must not contain newlines" ;;
esac

if [ -n "$destdir" ]; then
  case "$destdir" in
    /*) ;;
    *) destdir="$(pwd -P)/$destdir" ;;
  esac
  case "/$destdir/" in
    */../*|*/./*) die "destdir must not contain '.' or '..' components: $destdir" ;;
  esac
  while [ "$destdir" != "/" ] && [[ "$destdir" == */ ]]; do
    destdir="${destdir%/}"
  done
fi
while [ "$prefix" != "/" ] && [[ "$prefix" == */ ]]; do
  prefix="${prefix%/}"
done

if [ "$destdir" = "/" ]; then
  install_root="/${prefix#/}"
else
  install_root="${destdir}${prefix}"
fi
manifest_rel="share/lcc/install-manifest.sha256"
install_path() {
  printf '%s/%s' "${install_root%/}" "$1"
}
manifest="$(install_path "$manifest_rel")"

assert_no_symlink_components() {
  local path="$1"
  local current="/"
  local component
  local -a components=()

  case "$path" in
    /*) ;;
    *) die "internal error: destination path is not absolute: $path" ;;
  esac
  IFS='/' read -r -a components <<< "${path#/}"
  for component in "${components[@]}"; do
    [ -n "$component" ] || continue
    current="${current%/}/$component"
    if [ -L "$current" ]; then
      die "refusing destination path with symbolic-link component: $current"
    fi
  done
}

assert_no_symlink_components "$install_root"

package_paths=(
  bin/clightgen
  bin/lcc
  lib/compcert/include/float.h
  lib/compcert/include/iso646.h
  lib/compcert/include/stdalign.h
  lib/compcert/include/stdarg.h
  lib/compcert/include/stdbool.h
  lib/compcert/include/stddef.h
  lib/compcert/include/stdnoreturn.h
  lib/compcert/include/varargs.h
  lib/compcert/libcompcert.a
  share/compcert.ini
  share/lcc/LICENSE.CompCert
)

allowed_path() {
  local expected
  for expected in "${package_paths[@]}"; do
    [ "$1" = "$expected" ] && return 0
  done
  return 1
}

parse_manifest_line() {
  manifest_hash="${1%%  *}"
  manifest_path="${1#*  }"
  [ "$manifest_hash" != "$1" ] || return 1
  [ "${#manifest_hash}" -eq 64 ] || return 1
  case "$manifest_hash" in *[!0-9a-f]*) return 1 ;; esac
  allowed_path "$manifest_path"
}

remove_empty_install_dirs() {
  rmdir -- \
    "$install_root/lib/compcert/include" \
    "$install_root/lib/compcert" \
    "$install_root/lib" \
    "$install_root/bin" \
    "$install_root/share/lcc" \
    "$install_root/share" \
    "$install_root" 2>/dev/null || true
}

if [ "$uninstall" -eq 1 ]; then
  assert_no_symlink_components "$manifest"
  [ -f "$manifest" ] && [ ! -L "$manifest" ] ||
    die "no regular install manifest at $manifest"

  manifest_digest="$(sha256sum -- "$manifest" | awk '{print $1}')"
  manifest_hashes=()
  manifest_paths=()
  declare -A seen_manifest_paths=()
  retained=0
  while IFS= read -r line || [ -n "$line" ]; do
    parse_manifest_line "$line" || die "invalid or malformed manifest entry"
    [ -z "${seen_manifest_paths[$manifest_path]:-}" ] ||
      die "duplicate manifest entry: $manifest_path"
    seen_manifest_paths["$manifest_path"]=1
    manifest_hashes+=("$manifest_hash")
    manifest_paths+=("$manifest_path")
    target="$(install_path "$manifest_path")"
    assert_no_symlink_components "$target"
    if [ ! -e "$target" ] && [ ! -L "$target" ]; then
      continue
    fi
    if [ ! -f "$target" ] || [ -L "$target" ]; then
      printf 'install.sh: retaining non-regular installed path: %s\n' "$target" >&2
      retained=1
      continue
    fi
    actual_hash="$(sha256sum -- "$target" | awk '{print $1}')"
    if [ "$actual_hash" != "$manifest_hash" ]; then
      printf 'install.sh: retaining locally modified file: %s\n' "$target" >&2
      retained=1
    fi
  done < "$manifest"

  for expected in "${package_paths[@]}"; do
    [ -n "${seen_manifest_paths[$expected]:-}" ] ||
      die "manifest is missing expected entry: $expected"
  done
  [ "${#manifest_paths[@]}" -eq "${#package_paths[@]}" ] ||
    die "manifest contains an unexpected number of entries"
  if [ "$retained" -ne 0 ]; then
    die "uninstall cancelled; manifest retained and no files removed"
  fi

  current_manifest_digest="$(sha256sum -- "$manifest" | awk '{print $1}')"
  [ "$current_manifest_digest" = "$manifest_digest" ] ||
    die "manifest changed during uninstall preflight"
  for index in "${!manifest_paths[@]}"; do
    manifest_path="${manifest_paths[$index]}"
    manifest_hash="${manifest_hashes[$index]}"
    target="$(install_path "$manifest_path")"
    assert_no_symlink_components "$target"
    if [ ! -e "$target" ] && [ ! -L "$target" ]; then
      continue
    fi
    [ -f "$target" ] && [ ! -L "$target" ] ||
      die "installed path changed during uninstall preflight: $target"
    actual_hash="$(sha256sum -- "$target" | awk '{print $1}')"
    [ "$actual_hash" = "$manifest_hash" ] ||
      die "installed file changed during uninstall preflight: $target"
    assert_no_symlink_components "$target"
    rm -- "$target"
  done
  assert_no_symlink_components "$manifest"
  [ -f "$manifest" ] && [ ! -L "$manifest" ] ||
    die "manifest changed during uninstall preflight"
  rm -- "$manifest"
  remove_empty_install_dirs
  printf 'Removed lcc installation from %s\n' "$install_root"
  exit 0
fi

for command in install sha256sum sort find awk file ar; do
  command -v "$command" >/dev/null 2>&1 || die "required command not found: $command"
done
if [ "$strip_binaries" -eq 1 ]; then
  command -v strip >/dev/null 2>&1 || die "required command not found: strip"
fi

binary_dir="$repo_root/.lake/build/bin"
upstream="$(cd "$upstream" 2>/dev/null && pwd)" ||
  die "upstream checkout is not a directory: $upstream"
for binary in lcc clightgen; do
  [ -x "$binary_dir/$binary" ] ||
    die "missing $binary_dir/$binary; run 'lake build lcc clightgen' first"
  binary_format="$(LC_ALL=C file -b "$binary_dir/$binary")"
  case "$binary_format" in
    "ELF 64-bit LSB"*"executable, x86-64"*) ;;
    *) die "$binary is not an x86-64 Linux ELF executable: $binary_format" ;;
  esac
done

[ -f "$upstream/LICENSE" ] || die "missing CompCert license: $upstream/LICENSE"
[ -f "$upstream/compcert.ini" ] ||
  die "missing upstream configuration: $upstream/compcert.ini"
[ -f "$upstream/runtime/libcompcert.a" ] ||
  die "missing runtime library: $upstream/runtime/libcompcert.a"

config_value() {
  awk -F= -v key="$1" '$1 == key { print substr($0, length(key) + 2); exit }' \
    "$upstream/compcert.ini"
}

for expected in \
  arch=x86 model=64 abi=standard endianness=little system=linux \
  has_runtime_lib=true has_standard_headers=true; do
  key="${expected%%=*}"
  value="${expected#*=}"
  actual="$(config_value "$key")"
  [ "$actual" = "$value" ] ||
    die "upstream compcert.ini is not the required x86-64 Linux configuration: expected $expected"
done

mapfile -t runtime_members < <(ar t "$upstream/runtime/libcompcert.a")
[ "${#runtime_members[@]}" -gt 0 ] || die "runtime library is empty"
for member in "${runtime_members[@]}"; do
  member_format="$(ar p "$upstream/runtime/libcompcert.a" "$member" | LC_ALL=C file -b -)"
  case "$member_format" in
    "ELF 64-bit LSB relocatable, x86-64"*) ;;
    *) die "runtime member $member is not x86-64 ELF: $member_format" ;;
  esac
done

headers=(float.h iso646.h stdalign.h stdarg.h stdbool.h stddef.h stdnoreturn.h varargs.h)
for header in "${headers[@]}"; do
  [ -f "$upstream/runtime/include/$header" ] ||
    die "missing runtime header: $upstream/runtime/include/$header"
done

payload="$(mktemp -d)"
trap 'rm -rf -- "$payload"' EXIT
install -d "$payload/bin" "$payload/lib/compcert/include" "$payload/share/lcc"
install -m 0755 "$binary_dir/lcc" "$payload/bin/lcc"
install -m 0755 "$binary_dir/clightgen" "$payload/bin/clightgen"
if [ "$strip_binaries" -eq 1 ]; then
  strip --strip-unneeded "$payload/bin/lcc" "$payload/bin/clightgen"
fi
install -m 0644 "$upstream/runtime/libcompcert.a" "$payload/lib/compcert/libcompcert.a"
for header in "${headers[@]}"; do
  install -m 0644 "$upstream/runtime/include/$header" "$payload/lib/compcert/include/$header"
done
install -m 0644 "$upstream/LICENSE" "$payload/share/lcc/LICENSE.CompCert"

cat > "$payload/share/compcert.ini" <<'EOF'
stdlib_path=../lib/compcert
prepro=gcc
linker=gcc
asm=gcc
prepro_options=-m64 -U__GNUC__ -U__SIZEOF_INT128__ -E
asm_options=-m64 -c
linker_options=-m64
arch=x86
model=64
abi=standard
endianness=little
system=linux
has_runtime_lib=true
has_standard_headers=true
asm_supports_cfi=true
response_file_style=gnu
pic_supported=true
EOF
chmod 0644 "$payload/share/compcert.ini"

payload_manifest="$payload/$manifest_rel"
LC_ALL=C find "$payload" -type f ! -path "$payload_manifest" -printf '%P\n' |
  LC_ALL=C sort |
  while IFS= read -r relative; do
    allowed_path "$relative" || die "internal error: unexpected payload path: $relative"
    hash="$(sha256sum -- "$payload/$relative" | awk '{print $1}')"
    printf '%s  %s\n' "$hash" "$relative"
  done > "$payload_manifest"
chmod 0644 "$payload_manifest"

declare -A old_hashes=()
if [ -e "$manifest" ] || [ -L "$manifest" ]; then
  assert_no_symlink_components "$manifest"
  [ -f "$manifest" ] && [ ! -L "$manifest" ] ||
    die "existing manifest is not a regular file: $manifest"
  declare -A seen_old_paths=()
  while IFS= read -r line || [ -n "$line" ]; do
    parse_manifest_line "$line" || die "invalid or malformed existing manifest entry"
    [ -z "${seen_old_paths[$manifest_path]:-}" ] ||
      die "duplicate existing manifest entry: $manifest_path"
    seen_old_paths["$manifest_path"]=1
    assert_no_symlink_components "$(install_path "$manifest_path")"
    old_hashes["$manifest_path"]="$manifest_hash"
  done < "$manifest"
  for expected in "${package_paths[@]}"; do
    [ -n "${seen_old_paths[$expected]:-}" ] ||
      die "existing manifest is missing expected entry: $expected"
  done
  [ "${#old_hashes[@]}" -eq "${#package_paths[@]}" ] ||
    die "existing manifest contains an unexpected number of entries"
fi

while IFS= read -r line || [ -n "$line" ]; do
  parse_manifest_line "$line" || die "internal error: malformed payload manifest"
  target="$(install_path "$manifest_path")"
  assert_no_symlink_components "$target"
  if [ -e "$target" ] || [ -L "$target" ]; then
    if [ "$force" -eq 1 ]; then
      continue
    fi
    old_hash="${old_hashes[$manifest_path]:-}"
    if [ -z "$old_hash" ] || [ ! -f "$target" ] || [ -L "$target" ]; then
      die "refusing to replace untracked path: $target (use --force to override)"
    fi
    actual_hash="$(sha256sum -- "$target" | awk '{print $1}')"
    [ "$actual_hash" = "$old_hash" ] ||
      die "refusing to replace locally modified file: $target (use --force to override)"
  fi
done < "$payload_manifest"

assert_no_symlink_components "$install_root"
install -d "$install_root/bin" "$install_root/lib/compcert/include" "$install_root/share/lcc"
assert_no_symlink_components "$install_root/bin"
assert_no_symlink_components "$install_root/lib/compcert/include"
assert_no_symlink_components "$install_root/share/lcc"

install_payload_file() {
  local mode="$1"
  local relative="$2"
  local target
  target="$(install_path "$relative")"
  assert_no_symlink_components "$target"
  install -m "$mode" "$payload/$relative" "$target"
  assert_no_symlink_components "$target"
}

install_payload_file 0755 bin/lcc
install_payload_file 0755 bin/clightgen
install_payload_file 0644 lib/compcert/libcompcert.a
for header in "${headers[@]}"; do
  install_payload_file 0644 "lib/compcert/include/$header"
done
install_payload_file 0644 share/compcert.ini
install_payload_file 0644 share/lcc/LICENSE.CompCert
assert_no_symlink_components "$manifest"
install -m 0644 "$payload_manifest" "$manifest"
assert_no_symlink_components "$manifest"

printf 'Installed lcc and clightgen under %s\n' "$install_root"
printf 'CompCert license: %s\n' "$install_root/share/lcc/LICENSE.CompCert"
