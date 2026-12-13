#!/usr/bin/env bash
# Check all local library, executable and separately importable modules.
# Prefix with ../lean-job on the shared build host.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
mkdir -p .lake
work=$(mktemp -d .lake/lcc-axioms.XXXXXX)
trap 'rm -rf "$work"' EXIT

# Treat missing tracked files and failed inventory commands as errors.
paths=(LCC.lean LCCMain.lean ClightgenMain.lean 'LCC/*.lean')
git ls-files -z --cached --others --exclude-standard -- "${paths[@]}" > "$work/inventory"
library=()
separate=()
compiler=()
exporter=()
while IFS= read -r -d '' path; do
  if [[ ! -f "$path" || -L "$path" ]]; then
    printf 'Unexpected local module %s\n' "$path" >&2
    exit 1
  fi
  mod=${path%.lean}
  mod=${mod//\//.}
  [[ "$mod" =~ ^[a-zA-Z0-9_.]+$ ]] || { echo "Unsupported module name $mod" >&2; exit 1; }
  case "$mod" in
    LCC.Driver.Plan|LCC.Driver.PipelineTest|LCC.Flocq.Tests) separate+=("$mod") ;;
    LCCMain|LCC.Driver.EntryProof|LCC.Driver.Integration.Command) compiler+=("$mod") ;;
    ClightgenMain|LCC.Driver.Integration.Clightgen) exporter+=("$mod") ;;
    *) library+=("$mod") ;;
  esac
done < "$work/inventory"
(( ${#library[@]} > 0 && ${#separate[@]} == 3 && ${#compiler[@]} == 3 && ${#exporter[@]} == 2 ))

# Keep main declarations separate. Independent scripts and tests may be
# explicitly imported. All other modules must be exported by the root.
lake build LCC "${separate[@]}" "${compiler[@]}" "${exporter[@]}"
printf 'Checking %s library modules via LCC\n' "${#library[@]}"
LCC_AUDIT_MODULES="${library[*]}" lake env lean -DwarningAsError=true tests/integration/Axioms.lean
audit_group() {
  local group=$1
  shift
  printf 'Checking %s modules in %s\n' "$#" "$group"
  {
    printf 'import %s\n' "$@"
    cat tests/integration/Axioms.lean
  } > "$work/$group.lean"
  LCC_AUDIT_MODULES="$*" lake env lean -DwarningAsError=true "$work/$group.lean"
}
audit_group Standalone "${separate[@]}"
audit_group Compiler "${compiler[@]}"
audit_group Exporter "${exporter[@]}"
