#!/usr/bin/env bash
# Fetch the independent tools for tests/aarch64-forms.py and tests/aarch64-linux.py
# into .lake/tools, without installing anything: GNU binutils for AArch64,
# qemu-system-aarch64, and four kernels of Ubuntu for arm64. The packages are
# unpacked with dpkg -x; nothing outside the repository is changed.
#
#   tests/aarch64-tools.sh
#
# Needs apt-get (for `download` only), dpkg and curl, on Ubuntu 22.04 for amd64.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
tools=$repo/.lake/tools
ports=http://ports.ubuntu.com/ubuntu-ports/pool/main/l/linux
mkdir -p "$tools/debs" "$tools/x"
cd "$tools/debs"
ls binutils-aarch64-linux-gnu_*.deb > /dev/null 2>&1 || apt-get download binutils-aarch64-linux-gnu
ls qemu-system-arm_*.deb > /dev/null 2>&1 || apt-get download qemu-system-arm
listing=$(curl -s --retry 3 "$ports/")
[ -n "$listing" ] || { echo "no answer from $ports" >&2; exit 1; }
# The newest build of each series; generic-64k has pages of 64 KiB, the others of 4 KiB.
for kernel in 5.15.0/generic 6.8.0/generic 6.17.0/generic 6.8.0/generic-64k; do
  series=${kernel%/*} flavour=${kernel#*/}
  ls "linux-image-unsigned-$series-"*"-${flavour}_"*.deb > /dev/null 2>&1 && continue
  deb=$(grep -o "linux-image-unsigned-$series-[0-9]*-${flavour}_[^\"]*arm64.deb" <<< "$listing" | sort -u -t- -k5,5n | tail -1)
  [ -n "$deb" ] || { echo "no kernel $series $flavour for arm64 at $ports" >&2; continue; }
  curl -s --retry 3 -o "$deb" "$ports/$deb"
done
for deb in *.deb; do
  name=${deb%%_*}
  [ -d "$tools/x/$name" ] || { mkdir -p "$tools/x/$name"; dpkg -x "$deb" "$tools/x/$name"; }
done
export LD_LIBRARY_PATH=$tools/x/binutils-aarch64-linux-gnu/usr/lib/x86_64-linux-gnu
"$tools/x/binutils-aarch64-linux-gnu/usr/bin/aarch64-linux-gnu-as" --version | head -1
"$tools/x/qemu-system-arm/usr/bin/qemu-system-aarch64" --version | head -1
ls "$tools"/x/linux-image-*/boot/vmlinuz-*
