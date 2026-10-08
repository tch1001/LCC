#!/usr/bin/env bash
# Full, fail-closed engineering validation for an x86-64 Linux LCC candidate.
# Distribution authorization is an explicit additional mode.
set -uo pipefail

umask 077

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
run_id="$(date -u +%Y%m%dT%H%M%SZ)-$$"
artifact_dir="${RELEASE_ARTIFACT_DIR:-${TMPDIR:-/tmp}/lcc-release-validation-$run_id}"
compcert_root="${COMPCERT_ROOT:-$root/..}"
config_file="${COMPCERT_CONFIG:-$compcert_root/compcert.ini}"
ccomp="${CCOMP:-$compcert_root/ccomp}"
runtime_dir="${RUNTIME:-$compcert_root/runtime}"
install_root="${RELEASE_INSTALL_ROOT:-}"
approval_dir="${RELEASE_APPROVAL_DIR:-}"
upstream_clightgen="${UPSTREAM_CLIGHTGEN:-$compcert_root/clightgen}"
upstream_test_dir="${UPSTREAM_TEST_DIR:-$compcert_root/test}"
lake_bin="${LAKE:-$(command -v lake 2>/dev/null || true)}"
build_lock="${LCC_RELEASE_BUILD_LOCK:-/tmp/lcc-wave134-build.lock}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS-2}"
export LCC_BUILD_MEMORY_KIB="${LCC_BUILD_MEMORY_KIB-41943040}"
validation_lock="${LCC_RELEASE_VALIDATION_LOCK:-/tmp/lcc-release-validation.lock}"
validation_mode=engineering

corpus_timeout=180
runtime_timeout=120
performance_timeout=180
performance_max_seconds=30
performance_max_slowdown=20

if [ "${1:-}" = "--distribution" ]; then
  validation_mode=distribution
  shift
fi

if [ "${1:-}" = "--help" ]; then
  cat <<'EOF'
Usage: tools/validate-release.sh [--distribution]

Required environment:
  COMPCERT_ROOT          built upstream CompCert checkout beside this checkout
  RELEASE_INSTALL_ROOT  independently staged installation prefix
  UPSTREAM_CLIGHTGEN     built upstream clightgen executable
  UPSTREAM_TEST_DIR     external clone of the pinned CompCert-small-tests suite

Distribution-mode environment:
  RELEASE_APPROVAL_DIR  directory containing commit-bound authorization records

Optional environment:
  RELEASE_ARTIFACT_DIR  new or empty directory for the validation receipt
  COMPCERT_CONFIG       upstream-compatible configuration file
  CCOMP, RUNTIME, LAKE  explicit tool/input paths
  COQC                 optional Coq compiler executable (resolved and hashed)
  LEAN_NUM_THREADS      positive decimal thread count for builds (default: 2)
  LCC_BUILD_MEMORY_KIB  per-process build virtual-memory limit in KiB (41943040)
  LCC_RELEASE_BUILD_LOCK  shared build lock owned by tools/build.sh
  LCC_RELEASE_VALIDATION_LOCK  run-wide exclusivity lock path

The default engineering mode validates a clean technical candidate without a
tag or public-distribution authorization. --distribution adds signed-tag and
commit-bound authorization gates. Neither mode has skipped technical gates.
EOF
  exit 0
fi

if [ "$#" -ne 0 ]; then
  printf 'unknown argument: %s\n' "$1" >&2
  exit 2
fi

if [ -e "$artifact_dir" ] && find "$artifact_dir" -mindepth 1 -print -quit 2>/dev/null | grep -q .; then
  printf 'release artifact directory is not empty: %s\n' "$artifact_dir" >&2
  exit 2
fi
mkdir -p "$artifact_dir/logs" "$artifact_dir/metadata" "$artifact_dir/work"

summary="$artifact_dir/gates.tsv"
printf 'gate\tstatus\tduration_seconds\n' > "$summary"
overall_status=0
last_gate_status=0
finalized=0

hash_external_input() {
  local label="$1" path="$2" digest
  if [ -f "$path" ]; then
    digest="$(sha256sum "$path" | awk '{print $1}')" || return 1
    printf '%s\t%s\t%s\n' "$digest" "$label" "$path"
  else
    printf 'missing external input for receipt: %s (%s)\n' "$label" "$path" >&2
    return 1
  fi
}

discover_regression_scripts() {
  find "$root/tests" -maxdepth 1 -type f -name '*.sh' ! -name 'run.sh' \
    -printf 'tests/%f\n' | sort
}

write_source_manifest() {
  local destination="$1"
  (
    cd "$root" || exit 1
    git ls-files -z | xargs -0 sha256sum --
  ) > "$destination"
}

hash_resolved_tool() {
  local executable="$1" resolved canonical
  resolved="$(type -P "$executable")" || return 1
  [ -f "$resolved" ] && [ -x "$resolved" ] || return 1
  canonical="$(realpath "$resolved")" || return 1
  printf 'tool=%s\tresolved=%s\n' "$executable" "$canonical" || return 1
  sha256sum -- "$resolved"
}

resolve_coq_tool() {
  local resolved opam_bin
  if [ -n "${COQC:-}" ]; then
    type -P "$COQC"
  elif resolved="$(type -P coqc)"; then
    printf '%s\n' "$resolved"
  elif resolved="$(type -P rocq)"; then
    printf '%s\n' "$resolved"
  else
    opam_bin="$(opam var bin --switch=default 2>/dev/null)" || return 1
    if [ -x "$opam_bin/coqc" ]; then
      printf '%s\n' "$opam_bin/coqc"
    elif [ -x "$opam_bin/rocq" ]; then
      printf '%s\n' "$opam_bin/rocq"
    else
      return 1
    fi
  fi
}

write_tooling_inventory() {
  local key executable component variable lean_prefix
  for key in prepro asm linker; do
    executable="$(sed -n "s/^$key=//p" "$config_file")" || return 1
    [ -n "$executable" ] || return 1
    hash_resolved_tool "$executable" || return 1
  done
  for executable in cc gcc gdb readelf objdump objcopy lean "$lake_bin"; do
    hash_resolved_tool "$executable" || return 1
  done
  executable="$(resolve_coq_tool)" || return 1
  hash_resolved_tool "$executable" || return 1
  lean_prefix="$(lean --print-prefix)" || return 1
  hash_resolved_tool "$lean_prefix/bin/lean" || return 1
  hash_resolved_tool "$lean_prefix/bin/lake" || return 1
  for component in cc1 as collect2 ld; do
    executable="$(gcc "-print-prog-name=$component")" || return 1
    hash_resolved_tool "$executable" || return 1
  done
  for variable in PATH CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH LIBRARY_PATH \
      COMPILER_PATH GCC_EXEC_PREFIX LD_LIBRARY_PATH LD_PRELOAD LANG LC_ALL \
      LC_CTYPE TZ SOURCE_DATE_EPOCH LEAN_TOOLCHAIN ELAN_TOOLCHAIN ELAN_HOME \
      LEAN_PATH LEAN_CC LEAN_NUM_THREADS LCC_BUILD_MEMORY_KIB COQC; do
    printf 'environment:%s=%s\n' "$variable" "${!variable-}" || return 1
  done
  gcc -print-search-dirs
}

write_external_integrity_manifest() {
  local destination="$1"
  {
    printf '%s\n' '[compcert-head]' || return 1
    git -C "$compcert_root" rev-parse HEAD || return 1
    printf '%s\n' '[upstream-test-head]' || return 1
    git -C "$upstream_test_dir" rev-parse HEAD || return 1
    printf '%s\n' '[fixed-files]' || return 1
    sha256sum -- \
      "$ccomp" \
      "$config_file" \
      "$compcert_root/Makefile.config" \
      "$runtime_dir/libcompcert.a" \
      "$compcert_root/cfrontend/Clight.vo" \
      "$upstream_clightgen" \
      "$install_root/bin/lcc" \
      "$install_root/bin/clightgen" \
      "$install_root/share/compcert.ini" \
      "$install_root/lib/compcert/libcompcert.a" \
      "$install_root/lib/compcert/include/stdarg.h" || return 1
    printf '%s\n' '[runtime-and-installed-headers]' || return 1
    find -L "$runtime_dir/include" "$install_root/lib/compcert/include" \
      -type f -print0 | sort -z | xargs -0 -r sha256sum -- || return 1
    printf '%s\n' '[resolved-tools-and-environment]' || return 1
    write_tooling_inventory || return 1
    printf '%s\n' '[upstream-test-files]' || return 1
    (
      cd "$upstream_test_dir" || exit 1
      git ls-files -z | xargs -0 sha256sum --
    ) || return 1
    if [ -n "$approval_dir" ] && [ -d "$approval_dir" ]; then
      printf '%s\n' '[distribution-records]' || return 1
      find "$approval_dir" -maxdepth 1 -type f -print0 | sort -z \
        | xargs -0 -r sha256sum -- || return 1
    fi
  } > "$destination"
}

write_candidate_binary_manifest() {
  sha256sum -- \
    "$root/.lake/build/bin/lcc" \
    "$root/.lake/build/bin/clightgen" > "$1"
}

write_release_result() {
  local completed commit result=FAIL
  completed="$(date -u +%Y-%m-%dT%H:%M:%SZ)" || return 1
  commit="$(git -C "$root" rev-parse HEAD)" || return 1
  if [ "$overall_status" -eq 0 ]; then result=PASS; fi
  printf 'result=%s\nmode=%s\ncompleted_utc=%s\nrepository=%s\nartifact_dir=%s\ncommit=%s\n' \
    "$result" "$validation_mode" "$completed" "$root" "$artifact_dir" "$commit" \
    > "$artifact_dir/release-result.txt"
}

write_artifact_manifest() {
  local temporary="$artifact_dir/.artifacts.sha256.tmp"
  find "$artifact_dir" -type f \
    ! -name artifacts.sha256 ! -name .artifacts.sha256.tmp -print0 \
    | sort -z | xargs -0 sha256sum -- > "$temporary" &&
    mv "$temporary" "$artifact_dir/artifacts.sha256"
}

finalize() {
  local shell_status="$1"
  local collection_failed=0 manifest_failed=0
  if [ "$finalized" -eq 1 ]; then
    return
  fi
  finalized=1
  trap - EXIT
  if [ "$shell_status" -ne 0 ]; then
    overall_status=1
  fi

  git -C "$root" status --porcelain=v1 \
    > "$artifact_dir/metadata/git-status.txt" 2>&1 || collection_failed=1
  git -C "$root" diff --binary \
    > "$artifact_dir/metadata/worktree.diff" 2>&1 || collection_failed=1
  git -C "$root" diff --cached --binary \
    > "$artifact_dir/metadata/index.diff" 2>&1 || collection_failed=1
  write_source_manifest "$artifact_dir/metadata/source-files.sha256" \
    2>&1 || collection_failed=1

  {
    hash_external_input ccomp "$ccomp" || collection_failed=1
    hash_external_input compcert-config "$config_file" || collection_failed=1
    hash_external_input compcert-makefile-config "$compcert_root/Makefile.config" || collection_failed=1
    hash_external_input compcert-runtime "$runtime_dir/libcompcert.a" || collection_failed=1
    hash_external_input compcert-clight-vo "$compcert_root/cfrontend/Clight.vo" || collection_failed=1
    hash_external_input upstream-clightgen "$upstream_clightgen" || collection_failed=1
    hash_external_input built-lcc "$root/.lake/build/bin/lcc" || collection_failed=1
    hash_external_input built-clightgen "$root/.lake/build/bin/clightgen" || collection_failed=1
    if [ -n "$install_root" ]; then
      hash_external_input installed-lcc "$install_root/bin/lcc" || collection_failed=1
      hash_external_input installed-clightgen "$install_root/bin/clightgen" || collection_failed=1
      hash_external_input installed-config "$install_root/share/compcert.ini" || collection_failed=1
      hash_external_input installed-runtime "$install_root/lib/compcert/libcompcert.a" || collection_failed=1
    fi
    if [ -n "$approval_dir" ] && [ -d "$approval_dir" ]; then
      find "$approval_dir" -maxdepth 1 -type f -print0 | sort -z \
        > "$artifact_dir/metadata/approval-inventory.list0" || collection_failed=1
      while IFS= read -r -d '' approval; do
        hash_external_input approval "$approval" || collection_failed=1
      done < "$artifact_dir/metadata/approval-inventory.list0" || collection_failed=1
    fi
  } > "$artifact_dir/metadata/external-inputs.sha256" || collection_failed=1

  if [ "$collection_failed" -ne 0 ]; then
    overall_status=1
  fi
  if ! write_release_result; then
    overall_status=1
    write_release_result || true
  fi
  if ! write_artifact_manifest; then
    overall_status=1
    manifest_failed=1
    write_release_result || true
    write_artifact_manifest || true
  fi
  printf 'Candidate validation (%s): %s\nReceipt: %s\n' "$validation_mode" \
    "$(if [ "$overall_status" -eq 0 ]; then printf PASS; else printf FAIL; fi)" \
    "$artifact_dir"
  if [ "$manifest_failed" -ne 0 ]; then
    printf '%s\n' 'receipt manifest generation failed' >&2
  fi
  exit "$overall_status"
}
trap 'finalize $?' EXIT
trap 'overall_status=1; exit 130' INT TERM

record_gate() {
  local name="$1" status="$2" duration="$3"
  if ! printf '%s\t%s\t%s\n' "$name" "$status" "$duration" >> "$summary"; then
    overall_status=1
    return 1
  fi
  printf '[%s] %s (%ss)\n' "$status" "$name" "$duration"
  if [ "$status" != PASS ]; then
    overall_status=1
  fi
}

run_gate() {
  local name="$1"
  shift
  local started finished status label log
  local timing_failed=0
  local pipeline_status=()
  started="$(date +%s)" || { started=0; timing_failed=1; }
  log="$artifact_dir/logs/$name.log"
  printf '\n===== %s =====\n' "$name"
  ( "$@" ) 2>&1 | tee "$log"
  pipeline_status=("${PIPESTATUS[@]}")
  status=0
  if [ "${pipeline_status[0]}" -ne 0 ]; then
    status="${pipeline_status[0]}"
  elif [ "${pipeline_status[1]}" -ne 0 ]; then
    status="${pipeline_status[1]}"
  fi
  finished="$(date +%s)" || { finished=0; timing_failed=1; }
  if [ "$timing_failed" -ne 0 ]; then status=1; fi
  if [ "$status" -eq 0 ]; then
    label=PASS
  else
    label=FAIL
  fi
  record_gate "$name" "$label" "$((finished - started))" || status=1
  last_gate_status="$status"
}

block_remaining_gates() {
  local gate
  local gates=(provenance build axioms platform-abi smoke installation corpus performance unsupported-features integrity)
  if [ "$validation_mode" = distribution ]; then
    gates=(provenance distribution-authorization build axioms platform-abi smoke installation corpus performance unsupported-features integrity)
  fi
  for gate in "${gates[@]}"; do
    record_gate "$gate" BLOCKED 0
  done
}

require_command() {
  command -v "$1" >/dev/null 2>&1 || {
    printf 'missing required command: %s\n' "$1" >&2
    return 1
  }
}

require_file() {
  [ -f "$1" ] || {
    printf 'missing required file: %s\n' "$1" >&2
    return 1
  }
}

require_executable() {
  [ -x "$1" ] || {
    printf 'missing required executable: %s\n' "$1" >&2
    return 1
  }
}

preflight_gate() {
  local failed=0 command_name required_path
  local resolved_parent resolved_compcert upstream_status upstream_path upstream_commit timestamp
  if [[ ! "$LEAN_NUM_THREADS" =~ ^[1-9][0-9]*$ ]]; then
    printf 'LEAN_NUM_THREADS must be a positive decimal integer: %q\n' "$LEAN_NUM_THREADS" >&2
    failed=1
  fi
  if [ "${LCC_BUILD_MEMORY_KIB+x}" = x ] &&
      [[ ! "$LCC_BUILD_MEMORY_KIB" =~ ^[1-9][0-9]*$ ]]; then
    printf 'LCC_BUILD_MEMORY_KIB must be a positive decimal integer: %q\n' "$LCC_BUILD_MEMORY_KIB" >&2
    failed=1
  fi
  for command_name in awk bash cc cmp date diff find flock gcc gdb getconf git grep head \
      lean make mktemp mv objcopy objdump perl python3 readelf realpath rg script sed sha256sum sort \
      stat tar tee timeout uname wc xargs; do
    require_command "$command_name" || failed=1
  done
  require_executable /usr/bin/time || failed=1
  [ -n "$lake_bin" ] && require_executable "$lake_bin" || {
    printf '%s\n' 'missing required Lake executable' >&2
    failed=1
  }
  local coq_tool
  if coq_tool="$(resolve_coq_tool)"; then
    hash_resolved_tool "$coq_tool" > "$artifact_dir/metadata/coq-tool.sha256" || failed=1
  else
    printf '%s\n' 'missing required Coq/Rocq compiler' >&2
    failed=1
  fi

  for required_path in \
      "$root/lakefile.toml" "$root/lean-toolchain" \
      "$root/docs/production-readiness.md" \
      "$root/tools/check-proof-boundary.sh" "$root/tests/ProofBoundary.lean" \
      "$root/tools/build.sh" \
      "$root/tests/run.sh" \
      "$config_file" "$compcert_root/Makefile.config" "$runtime_dir/libcompcert.a" \
      "$compcert_root/cfrontend/Clight.vo"; do
    require_file "$required_path" || failed=1
  done

  discover_regression_scripts > "$artifact_dir/metadata/regression-inventory.txt" || failed=1
  mapfile -t regression_scripts < "$artifact_dir/metadata/regression-inventory.txt" || failed=1
  if [ "${#regression_scripts[@]}" -eq 0 ]; then
    printf '%s\n' 'no top-level regression scripts discovered' >&2
    failed=1
  else
    for required_path in "${regression_scripts[@]}"; do
      require_file "$root/$required_path" || failed=1
    done
    printf 'regression inventory: %s scripts\n' "${#regression_scripts[@]}"
  fi
  require_executable "$ccomp" || failed=1
  require_executable "$upstream_clightgen" || failed=1
  require_executable "$root/tools/check-proof-boundary.sh" || failed=1
  require_executable "$root/tools/build.sh" || failed=1
  if [ "$validation_lock_acquired" -ne 1 ]; then
    printf 'cannot acquire exclusive validation lock: %s\n' "$validation_lock" >&2
    failed=1
  fi

  if [ -z "$install_root" ]; then
    printf '%s\n' 'RELEASE_INSTALL_ROOT is required' >&2
    failed=1
  elif [ ! -d "$install_root" ]; then
    printf 'installation root does not exist: %s\n' "$install_root" >&2
    failed=1
  fi
  if [ "$validation_mode" = distribution ]; then
    if [ -z "$approval_dir" ]; then
      printf '%s\n' 'RELEASE_APPROVAL_DIR is required in distribution mode' >&2
      failed=1
    elif [ ! -d "$approval_dir" ]; then
      printf 'approval directory does not exist: %s\n' "$approval_dir" >&2
      failed=1
    fi
  fi

  resolved_parent="$(realpath -m "$root/..")" || failed=1
  resolved_compcert="$(realpath -m "$compcert_root")" || failed=1
  if [ "$resolved_parent" != "$resolved_compcert" ]; then
    printf 'CompCert must be the parent checkout because existing tests require that layout\n' >&2
    failed=1
  fi

  if [ ! -d "$upstream_test_dir/regression" ] || [ ! -d "$upstream_test_dir/c" ]; then
    printf 'upstream test suite is unavailable: %s\n' "$upstream_test_dir" >&2
    failed=1
  else
    require_file "$upstream_test_dir/regression/Makefile" || failed=1
    require_file "$upstream_test_dir/regression/Runtest" || failed=1
    upstream_status="$(git -C "$upstream_test_dir" status --porcelain=v1)" || failed=1
    if [ -n "$upstream_status" ]; then
      printf 'upstream test suite must be a clean checkout: %s\n' "$upstream_test_dir" >&2
      failed=1
    fi
    upstream_path="$(realpath "$upstream_test_dir")" || failed=1
    upstream_commit="$(git -C "$upstream_test_dir" rev-parse HEAD)" || failed=1
    printf 'path=%s\ncommit=%s\n' "$upstream_path" "$upstream_commit" \
      > "$artifact_dir/metadata/upstream-test-suite.txt" 2>&1 || failed=1
    (
      cd "$upstream_test_dir" || exit 1
      git ls-files -z | xargs -0 sha256sum --
    ) > "$artifact_dir/metadata/upstream-test-files.sha256" 2>&1 || failed=1
  fi

  local corpus_count
  corpus_count="$(find "$root/tests/c" -maxdepth 1 -type f -name '*.c' | wc -l)" || failed=1
  if [ "$corpus_count" -lt 84 ]; then
    printf 'candidate corpus may not shrink below 84 C files; found %s\n' "$corpus_count" >&2
    failed=1
  fi
  find "$root/tests/c" -maxdepth 1 -type f -name '*.c' -printf '%f\n' \
    | sort > "$artifact_dir/metadata/corpus-inventory.txt" || failed=1
  python3 - "$artifact_dir/metadata/corpus-inventory.txt" <<'PY' || failed=1
import pathlib
import re
import sys

names = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
numbers = []
for name in names:
    match = re.fullmatch(r"([0-9]+)_.+[.]c", name)
    if match is None:
        print(f"invalid corpus filename: {name}", file=sys.stderr)
        raise SystemExit(1)
    numbers.append(int(match.group(1)))
expected = list(range(1, len(numbers) + 1))
if numbers != expected:
    print(f"corpus prefixes are not contiguous: {numbers}", file=sys.stderr)
    raise SystemExit(1)
print(f"corpus inventory: {len(numbers)} contiguous tests")
PY

  timestamp="$(date -u +%Y-%m-%dT%H:%M:%SZ)" || failed=1
  {
    printf 'date_utc=%s\n' "$timestamp" || failed=1
    printf 'LEAN_NUM_THREADS=%s\n' "$LEAN_NUM_THREADS" || failed=1
    printf 'LCC_BUILD_MEMORY_KIB=%s\n' "${LCC_BUILD_MEMORY_KIB-(inherited)}" || failed=1
    uname -a || failed=1
    "$lake_bin" --version || failed=1
    lean --version || failed=1
    gcc --version | sed -n '1p' || failed=1
    "$ccomp" -version 2>&1 | sed -n '1,4p' || failed=1
    git --version || failed=1
    python3 --version || failed=1
    readelf --version | sed -n '1p' || failed=1
    objdump --version | sed -n '1p' || failed=1
  } > "$artifact_dir/metadata/tool-versions.txt" 2>&1 || failed=1
  return "$failed"
}

provenance_gate() {
  set -euo pipefail
  local head worktree_status
  [ "$(git -C "$root" rev-parse --show-toplevel)" = "$root" ]
  worktree_status="$(git -C "$root" status --porcelain=v1)" || return 1
  if [ -n "$worktree_status" ]; then
    printf '%s\n' 'candidate validation requires a clean index and worktree' >&2
    git -C "$root" status --short >&2
    return 1
  fi
  head="$(git -C "$root" rev-parse HEAD)"
  printf 'commit=%s\nmode=%s\n' "$head" "$validation_mode" \
    > "$artifact_dir/metadata/release-ref.txt"
  printf '%s\n' "$head" > "$artifact_dir/metadata/head.before"
  write_source_manifest "$artifact_dir/metadata/source-files.before.sha256"
  write_external_integrity_manifest "$artifact_dir/metadata/external-inputs.before.sha256"
}

distribution_authorization_gate() {
  set -euo pipefail
  local head tag object_type
  head="$(git -C "$root" rev-parse HEAD)"
  mapfile -t tags < <(git -C "$root" tag --points-at "$head" | sort)
  if [ "${#tags[@]}" -ne 1 ] || [[ "${tags[0]}" != v[0-9]* ]]; then
    printf 'HEAD must have exactly one v* release tag; found: %s\n' "${tags[*]:-(none)}" >&2
    return 1
  fi
  tag="${tags[0]}"
  object_type="$(git -C "$root" cat-file -t "refs/tags/$tag")"
  if [ "$object_type" != tag ]; then
    printf 'release tag must be annotated: %s\n' "$tag" >&2
    return 1
  fi
  git -C "$root" verify-tag "$tag"
  printf 'tag=%s\n' "$tag" >> "$artifact_dir/metadata/release-ref.txt"

  local approval value
  for approval in license trust-boundary unsupported-scope; do
    local file="$approval_dir/$approval.approval"
    require_file "$file" || return 1
    grep -Fxq "commit=$head" "$file" || {
      printf '%s is not bound to commit %s\n' "$file" "$head" >&2
      return 1
    }
    value="$(sed -n 's/^approved-by=//p' "$file" | head -1)"
    [ -n "$value" ] || {
      printf '%s lacks approved-by\n' "$file" >&2
      return 1
    }
    value="$(sed -n 's/^approved-at=//p' "$file" | head -1)"
    [ -n "$value" ] || {
      printf '%s lacks approved-at\n' "$file" >&2
      return 1
    }
    value="$(sed -n 's/^decision=//p' "$file" | head -1)"
    [ "$value" = approved ] || {
      printf '%s decision is not approved\n' "$file" >&2
      return 1
    }
  done
}

build_gate() {
  set -euo pipefail
  env LAKE="$lake_bin" LCC_RELEASE_BUILD_LOCK="$build_lock" \
    LCC_BUILD_INVENTORY="$artifact_dir/metadata/parser-validator-inventory.txt" \
    "$root/tools/build.sh" LCC lcc clightgen
  require_executable "$root/.lake/build/bin/lcc"
  require_executable "$root/.lake/build/bin/clightgen"
  write_candidate_binary_manifest "$artifact_dir/metadata/candidate-binaries.before.sha256"
}

axiom_gate() {
  set -euo pipefail
  local output="$artifact_dir/metadata/axioms.txt"
  "$root/tools/check-proof-boundary.sh" | tee "$output"
}

config_field_is() {
  local key="$1" expected="$2"
  [ "$(sed -n "s/^$key=//p" "$config_file")" = "$expected" ] || {
    printf 'configuration requires %s=%s\n' "$key" "$expected" >&2
    return 1
  }
}

platform_gate() {
  set -euo pipefail
  [ "$(uname -s)" = Linux ]
  [ "$(uname -m)" = x86_64 ]
  [ "$(getconf LONG_BIT)" = 64 ]
  [ "$(python3 -c 'import sys; print(sys.byteorder)')" = little ]
  [[ "$(gcc -dumpmachine)" == x86_64*-linux* ]]
  config_field_is arch x86
  config_field_is model 64
  config_field_is abi standard
  config_field_is endianness little
  config_field_is system linux

  local work="$artifact_dir/work/platform"
  mkdir -p "$work"
  printf '%s\n' 'int probe(void) { return sizeof(void *) == 8 ? 0 : 1; }' > "$work/probe.c"
  "$root/.lake/build/bin/lcc" -conf "$config_file" -c "$work/probe.c" -o "$work/probe.o"
  readelf -h "$work/probe.o" > "$artifact_dir/metadata/platform-object.txt"
  grep -Eq 'Class:[[:space:]]+ELF64' "$artifact_dir/metadata/platform-object.txt"
  grep -Eq 'Data:[[:space:]]+2.s complement, little endian' "$artifact_dir/metadata/platform-object.txt"
  grep -Eq 'Machine:[[:space:]]+Advanced Micro Devices X86-64' "$artifact_dir/metadata/platform-object.txt"
}

smoke_gate() {
  set -euo pipefail
  local relative_script script suite_name suite_log suite_work corpus_count
  local inventory="$artifact_dir/metadata/regression-inventory.txt"
  local completed="$artifact_dir/metadata/regression-completed.txt"
  local -a scripts=()
  mapfile -t scripts < "$inventory" || return 1
  [ "${#scripts[@]}" -gt 0 ] || {
    printf '%s\n' 'regression inventory is empty' >&2
    return 1
  }
  : > "$completed" || return 1
  corpus_count="$(find "$root/tests/c" -maxdepth 1 -type f -name '*.c' | wc -l)"
  for relative_script in "${scripts[@]}"; do
    [ -n "$relative_script" ] || {
      printf '%s\n' 'regression inventory contains an empty entry' >&2
      return 1
    }
    script="$root/$relative_script"
    suite_name="${relative_script#tests/}"
    suite_name="${suite_name%.sh}"
    suite_log="$artifact_dir/logs/smoke-$suite_name.log"
    suite_work="$artifact_dir/work/smoke/$suite_name"
    mkdir -p "$suite_work/tmp" "$suite_work/artifacts"
    printf '\n--- %s ---\n' "$relative_script"
    if ! env -u CC -u GCC -u GDB -u READELF -u OBJDUMP -u RUNTIMEOUT \
      -u ARTIFACTS -u ABI_SMOKE_WORK -u UPSTREAM_REGRESSION_WORK -u UPSTREAM_SMOKE_WORK \
      -u EXPECTED_LCC_SHA256 \
      LCC="$root/.lake/build/bin/lcc" \
      CLIGHTGEN="$root/.lake/build/bin/clightgen" \
      CCOMP="$ccomp" \
      RUNTIME="$runtime_dir" \
      COMPCERT_RUNTIME="$runtime_dir" \
      TEST_DIR="$root/tests/c" EXPECTED_CASES="$corpus_count" \
      TIMEOUT=180 TIMEOUT_KILL_AFTER=5 \
      NEGATIVE_TIMEOUT=15s NEGATIVE_KILL_AFTER=2s INTERP_TIMEOUT=30 \
      GENERATED_C_COMPILE_TIMEOUT=180s GENERATED_C_RUNTIME_TIMEOUT=20s \
      GENERATED_C_KILL_AFTER=5s GENERATED_C_SEED=0x134056c0decafe \
      LCC_HASH_MANIFEST="$artifact_dir/metadata/candidate-binaries.before.sha256" \
      LAKE="$lake_bin" \
      TMPDIR="$suite_work/tmp" \
      ARTIFACT_ROOT="$suite_work/artifacts" \
      DIAGNOSTICS_RUNTIME_CHECK=1 \
      COMPCERT_ROOT="$compcert_root" \
      COMPCERT_CONFIG="$config_file" \
      UPSTREAM_CLIGHTGEN="$upstream_clightgen" \
      UPSTREAM_COMPCERT_CONFIG="$config_file" \
      UPSTREAM_TEST_DIR="$upstream_test_dir" \
      bash "$script" </dev/null 2>&1 | tee "$suite_log"; then
      printf 'regression failed: %s\n' "$relative_script" >&2
      return 1
    fi
    [ -s "$suite_log" ] || {
      printf 'regression produced no receipt log: %s\n' "$relative_script" >&2
      return 1
    }
    printf '%s\n' "$relative_script" >> "$completed" || return 1
  done
  cmp "$inventory" "$completed" || {
    printf '%s\n' 'completed regressions do not match the frozen inventory' >&2
    return 1
  }
}

installation_gate() {
  set -euo pipefail
  local installed_config="$install_root/share/compcert.ini"
  local work="$artifact_dir/work/installation"
  require_executable "$install_root/bin/lcc"
  require_executable "$install_root/bin/clightgen"
  require_file "$installed_config"
  require_file "$install_root/lib/compcert/libcompcert.a"
  require_file "$install_root/lib/compcert/include/stdarg.h"
  cmp "$root/.lake/build/bin/lcc" "$install_root/bin/lcc"
  cmp "$root/.lake/build/bin/clightgen" "$install_root/bin/clightgen"
  case "$(realpath "$install_root")" in
    "$(realpath "$root")"|"$(realpath "$root")"/*|\
    "$(realpath "$compcert_root")"|"$(realpath "$compcert_root")"/*)
      printf '%s\n' 'installation root must be independent of both source checkouts' >&2
      return 1
      ;;
  esac

  mkdir -p "$work/empty"
  printf '%s\n' 'int main(void) { return 42; }' > "$work/probe.c"
  (
    cd "$work/empty" || exit 1
    unset COMPCERT_CONFIG
    "$install_root/bin/lcc" -version
    "$install_root/bin/lcc" "$work/probe.c" -o "$work/probe"
    "$install_root/bin/clightgen" -o "$work/probe.v" "$work/probe.c"
  )
  local status=0
  "$work/probe" || status=$?
  [ "$status" -eq 42 ]
  [ -s "$work/probe.v" ]
  readelf -h "$work/probe" > "$artifact_dir/metadata/installed-executable.txt"
  grep -Eq 'Class:[[:space:]]+ELF64' "$artifact_dir/metadata/installed-executable.txt"
  grep -Eq 'Machine:[[:space:]]+Advanced Micro Devices X86-64' "$artifact_dir/metadata/installed-executable.txt"
}

corpus_gate() {
  set -euo pipefail
  local output="$artifact_dir/metadata/corpus.log"
  local count status
  count="$(find "$root/tests/c" -maxdepth 1 -type f -name '*.c' | wc -l)"
  set +e
  env -u CC -u GCC -u GDB -u READELF -u OBJDUMP \
    CCOMP="$ccomp" LCC="$root/.lake/build/bin/lcc" RUNTIME="$runtime_dir" \
    COMPCERT_CONFIG="$config_file" COMPCERT_RUNTIME="$runtime_dir" \
    TEST_DIR="$root/tests/c" EXPECTED_CASES="$count" TIMEOUT_KILL_AFTER=5 \
    TIMEOUT="$corpus_timeout" RUNTIMEOUT="$runtime_timeout" \
    bash "$root/tests/run.sh" | tee "$output"
  status=$?
  set -e
  grep -Eq "tests selected:[[:space:]]+$count$" "$output" || {
    printf 'corpus receipt did not account for all %s tests\n' "$count" >&2
    return 1
  }
  [ "$status" -eq 0 ]
}

measure_compile() {
  local compiler="$1" source="$2" destination="$3" timing="$4"
  shift 4
  timeout --kill-after=5 "$performance_timeout" \
    /usr/bin/time -f '%e' -o "$timing" \
    "$compiler" -conf "$config_file" "$@" -S "$source" -o "$destination"
  [ -s "$destination" ]
  grep -Eq '^[0-9]+([.][0-9]+)?$' "$timing"
}

performance_gate() {
  set -euo pipefail
  local report="$artifact_dir/metadata/performance.tsv"
  local case_name source flags ref_time lcc_time ratio
  local selected=(01_return42 44_sorts 48_vm)
  printf 'case\tccomp_seconds\tlcc_seconds\tslowdown\n' > "$report"
  for case_name in "${selected[@]}"; do
    source="$root/tests/c/$case_name.c"
    require_file "$source"
    local extra=()
    flags="$(sed -n 's|^// *FLAGS: *||p' "$source" | head -1)"
    if [ -n "$flags" ]; then
      read -r -a extra <<< "$flags"
    fi
    local work="$artifact_dir/work/performance/$case_name"
    mkdir -p "$work/ref" "$work/lcc"
    cp "$source" "$work/ref/u.c"
    cp "$source" "$work/lcc/u.c"
    measure_compile "$ccomp" "$work/ref/u.c" "$work/ref/u.s" "$work/ref/time" "${extra[@]}"
    measure_compile "$root/.lake/build/bin/lcc" "$work/lcc/u.c" "$work/lcc/u.s" "$work/lcc/time" "${extra[@]}"
    ref_time="$(cat "$work/ref/time")"
    lcc_time="$(cat "$work/lcc/time")"
    ratio="$(awk -v reference="$ref_time" -v actual="$lcc_time" \
      'BEGIN { if (reference < 0.1) reference = 0.1; printf "%.2f", actual / reference }')"
    printf '%s\t%s\t%s\t%s\n' "$case_name" "$ref_time" "$lcc_time" "$ratio" | tee -a "$report"
    awk -v actual="$lcc_time" -v ratio="$ratio" \
      -v max_seconds="$performance_max_seconds" -v max_ratio="$performance_max_slowdown" \
      'BEGIN { exit !(actual <= max_seconds && ratio <= max_ratio) }' || {
      printf '%s exceeds performance limits: <=%ss and <=%sx slowdown\n' \
        "$case_name" "$performance_max_seconds" "$performance_max_slowdown" >&2
      return 1
    }
  done
}

unsupported_features_gate() {
  set -euo pipefail
  local document="$root/docs/production-readiness.md"
  grep -Fq '<!-- engineering-blockers:start -->' "$document"
  grep -Fq '<!-- engineering-blockers:end -->' "$document"
  if sed -n '/<!-- engineering-blockers:start -->/,/<!-- engineering-blockers:end -->/p' "$document" \
      | grep -q '^- ENGINEERING-BLOCKER:'; then
    printf '%s\n' 'documented engineering blockers remain:' >&2
    sed -n '/<!-- engineering-blockers:start -->/,/<!-- engineering-blockers:end -->/p' "$document" \
      | grep '^- ENGINEERING-BLOCKER:' >&2
    return 1
  fi
  grep -Fq '## Supported Engineering Scope' "$document"
  grep -Fq '## Trust and Engineering Boundaries' "$document"
}

integrity_gate() {
  set -euo pipefail
  local expected_head current_head worktree_status upstream_status
  local source_after="$artifact_dir/metadata/source-files.after.sha256"
  local external_after="$artifact_dir/metadata/external-inputs.after.sha256"
  local binaries_after="$artifact_dir/metadata/candidate-binaries.after.sha256"

  expected_head="$(cat "$artifact_dir/metadata/head.before")"
  current_head="$(git -C "$root" rev-parse HEAD)"
  [ "$current_head" = "$expected_head" ] || {
    printf 'HEAD changed during validation: %s -> %s\n' "$expected_head" "$current_head" >&2
    return 1
  }
  worktree_status="$(git -C "$root" status --porcelain=v1)" || return 1
  if [ -n "$worktree_status" ]; then
    printf '%s\n' 'candidate index or worktree changed during validation' >&2
    git -C "$root" status --short >&2
    return 1
  fi
  upstream_status="$(git -C "$upstream_test_dir" status --porcelain=v1)" || return 1
  if [ -n "$upstream_status" ]; then
    printf '%s\n' 'upstream test checkout changed during validation' >&2
    git -C "$upstream_test_dir" status --short >&2
    return 1
  fi

  write_source_manifest "$source_after"
  cmp "$artifact_dir/metadata/source-files.before.sha256" "$source_after" || {
    printf '%s\n' 'tracked source hashes changed during validation' >&2
    return 1
  }
  write_external_integrity_manifest "$external_after"
  cmp "$artifact_dir/metadata/external-inputs.before.sha256" "$external_after" || {
    printf '%s\n' 'external input hashes changed during validation' >&2
    return 1
  }
  write_candidate_binary_manifest "$binaries_after"
  cmp "$artifact_dir/metadata/candidate-binaries.before.sha256" "$binaries_after" || {
    printf '%s\n' 'candidate executable hashes changed after build' >&2
    return 1
  }
  printf '%s\n' 'HEAD, tree, source, external inputs, and candidate binaries remained unchanged'
}

validation_lock_acquired=0
if command -v flock >/dev/null 2>&1 && exec 9>"$validation_lock"; then
  if flock -n 9; then
    validation_lock_acquired=1
  fi
fi

run_gate preflight preflight_gate
if [ "$last_gate_status" -ne 0 ]; then
  block_remaining_gates
  exit 1
fi

run_gate provenance provenance_gate
if [ "$validation_mode" = distribution ]; then
  run_gate distribution-authorization distribution_authorization_gate
fi
run_gate build build_gate
run_gate axioms axiom_gate
run_gate platform-abi platform_gate
run_gate smoke smoke_gate
run_gate installation installation_gate
run_gate corpus corpus_gate
run_gate performance performance_gate
run_gate unsupported-features unsupported_features_gate
run_gate integrity integrity_gate

exit "$overall_status"
