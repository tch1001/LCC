#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/.." && pwd)"

output=""
upstream="${COMPCERT_ROOT:-$repo_root/..}"
source_date_epoch="${SOURCE_DATE_EPOCH:-}"
accept_license=0
strip_binaries=0

usage() {
  cat <<'EOF'
Usage: tools/package.sh --accept-compcert-license [options]

Create a reproducible, relocatable x86-64 Linux binary archive from already
built lcc/clightgen executables and an existing upstream CompCert checkout.

Options:
  --output PATH       Output .tar.gz path (default: dist/<package>.tar.gz)
  --upstream PATH     Existing CompCert checkout (default: COMPCERT_ROOT or ..)
  --source-date-epoch SECONDS
                      Archive timestamp (default: SOURCE_DATE_EPOCH or git time)
  --strip             Strip packaged executables
  --accept-compcert-license
                      Confirm that you reviewed the CompCert license in the
                      upstream checkout; this script grants no license rights
  -h, --help          Show this help

This script performs no downloads and does not install into the host system.
EOF
}

die() {
  printf 'package.sh: %s\n' "$*" >&2
  exit 1
}

need_argument() {
  [ "$#" -ge 2 ] || die "missing argument for $1"
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --output)
      need_argument "$@"
      output="$2"
      shift 2
      ;;
    --upstream)
      need_argument "$@"
      upstream="$2"
      shift 2
      ;;
    --source-date-epoch)
      need_argument "$@"
      source_date_epoch="$2"
      shift 2
      ;;
    --strip)
      strip_binaries=1
      shift
      ;;
    --accept-compcert-license)
      accept_license=1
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

[ "$accept_license" -eq 1 ] ||
  die "pass --accept-compcert-license after reviewing $upstream/LICENSE"
[ -f "$upstream/LICENSE" ] || die "missing CompCert license: $upstream/LICENSE"

for command in tar gzip sha256sum git sed mktemp; do
  command -v "$command" >/dev/null 2>&1 || die "required command not found: $command"
done

version="$(sed -n 's/^version = "\([^"]*\)"/\1/p' "$repo_root/lakefile.toml")"
[ -n "$version" ] || die "cannot determine package version from lakefile.toml"
package_name="lcc-$version-x86_64-linux"

if [ -z "$output" ]; then
  output="$repo_root/dist/$package_name.tar.gz"
fi
case "$output" in
  *.tar.gz) ;;
  *) die "output path must end in .tar.gz: $output" ;;
esac

if [ -z "$source_date_epoch" ]; then
  source_date_epoch="$(git -C "$repo_root" log -1 --format=%ct -- . 2>/dev/null || true)"
fi
[ -n "$source_date_epoch" ] || source_date_epoch=0
case "$source_date_epoch" in
  ''|*[!0-9]*) die "source date epoch must be a nonnegative integer" ;;
esac

output_dir="$(dirname "$output")"
output_base="$(basename "$output")"
mkdir -p "$output_dir"
output_dir="$(cd "$output_dir" && pwd)"
output="$output_dir/$output_base"

stage="$(mktemp -d)"
archive_tmp="$(mktemp "$output_dir/.lcc-package.XXXXXX")"
checksum_tmp="$(mktemp "$output_dir/.lcc-checksum.XXXXXX")"
trap 'rm -rf -- "$stage"; rm -f -- "$archive_tmp" "$checksum_tmp"' EXIT

install_args=(
  --destdir "$stage"
  --prefix "/$package_name"
  --upstream "$upstream"
)
if [ "$strip_binaries" -eq 1 ]; then
  install_args+=(--strip)
fi
"$script_dir/install.sh" "${install_args[@]}"

tar --sort=name \
  --mtime="@$source_date_epoch" \
  --owner=0 --group=0 --numeric-owner \
  --format=gnu \
  -C "$stage" -cf - "$package_name" |
  gzip -n > "$archive_tmp"
chmod 0644 "$archive_tmp"
mv -f -- "$archive_tmp" "$output"

(
  cd "$output_dir"
  sha256sum -- "$output_base"
) > "$checksum_tmp"
chmod 0644 "$checksum_tmp"
mv -f -- "$checksum_tmp" "$output.sha256"

printf 'Created %s\n' "$output"
printf 'Checksum %s\n' "$output.sha256"
printf 'License copied from %s; this script grants no rights.\n' "$upstream/LICENSE"
