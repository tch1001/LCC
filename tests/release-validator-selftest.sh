#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
artifact_root="${ARTIFACT_ROOT:-${TMPDIR:-/tmp}}"
mkdir -p "$artifact_root"
work="$(mktemp -d "$artifact_root/lcc-release-validator-selftest.XXXXXX")"
trap 'printf "Release validator selftest artifacts: %s\n" "$work"' EXIT

sha256sum "$root/tools/validate-release.sh" "$root/tools/build.sh" \
  "$root/tests/release-validator-selftest.sh" "$root/tests/release-validator-selftest.py" \
  > "$work/inputs.sha256"
status=0
python3 "$root/tests/release-validator-selftest.py" "$root/tools/validate-release.sh" \
  "$work" || status=$?
sha256sum -c "$work/inputs.sha256" > "$work/input-stability.log" || status=1
find "$work" -type f ! -path "$work/artifacts.sha256" -print0 | sort -z \
  | xargs -0 sha256sum -- > "$work/artifacts.sha256" || status=1
exit "$status"
