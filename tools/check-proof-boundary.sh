#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

for command_name in perl rg sed sort; do
  command -v "$command_name" >/dev/null 2>&1 || {
    printf 'proof boundary requires %s\n' "$command_name" >&2
    exit 1
  }
done

scan_only=0
additional_sources=()
case "${1:-}" in
  "") ;;
  --scan-only) scan_only=1 ;;
  --extra-sources)
    shift
    (( $# > 0 )) || { echo 'expected additional Lean sources' >&2; exit 2; }
    additional_sources=("$@")
    ;;
  *)
    printf 'usage: %s [--scan-only | --extra-sources FILE ...]\n' "$0" >&2
    exit 2
    ;;
esac

declare -A seen_modules=()
queue=(LCC.Driver.Complements LCC.Driver.CompilerTrace)
boundary_sources=()

while ((${#queue[@]} > 0)); do
  module="${queue[0]}"
  queue=("${queue[@]:1}")
  if [[ -n "${seen_modules[$module]+present}" ]]; then
    continue
  fi
  seen_modules["$module"]=1

  source_path="${module//.//}.lean"
  if [[ ! -f "$source_path" ]]; then
    if [[ "$module" = LCC || "$module" = LCC.* ]]; then
      printf 'missing local proof source: %s\n' "$source_path" >&2
      exit 1
    fi
    continue
  fi
  boundary_sources+=("$source_path")

  if ! imports="$(sed -n '/^import /p' "$source_path")"; then
    printf 'proof import discovery failed: %s\n' "$source_path" >&2
    exit 1
  fi
  while IFS= read -r import_line; do
    import_line="${import_line#import }"
    for dependency in $import_line; do
      queue+=("$dependency")
    done
  done <<< "$imports"
done

if ! sorted_sources="$(printf '%s\n' "${boundary_sources[@]}" | sort -u)"; then
  printf '%s\n' 'proof source inventory sorting failed' >&2
  exit 1
fi
mapfile -t boundary_sources <<< "$sorted_sources"

runtime_modules=(
  LCC.Driver.CompilerProfile
  LCC.Driver.Pipeline
  LCC.Driver.FrontendHook
  LCC.Backend.Regalloc
  LCC.Backend.RegallocProfile
  LCC.Backend.Linearizeaux
  LCC.Backend.Inliningaux
  LCC.Backend.Selectionaux
  LCC.Backend.RTLgenaux
  LCC.X86.Asmexpand
)

for runtime_module in "${runtime_modules[@]}"; do
  if [[ -n "${seen_modules[$runtime_module]+present}" ]]; then
    printf 'proof boundary unexpectedly imports runtime glue: %s\n' "$runtime_module" >&2
    exit 1
  fi
done

strip_lean_comments_and_strings() {
  perl -0777 -pe '
    my $source = $_;
    my $clean = "";
    my $index = 0;
    my $depth = 0;
    my $in_string = 0;
    my $escaped = 0;
    while ($index < length($source)) {
      my $pair = substr($source, $index, 2);
      my $char = substr($source, $index, 1);
      if ($depth > 0) {
        if ($pair eq "/-") {
          $depth++;
          $clean .= "  ";
          $index += 2;
        } elsif ($pair eq "-/") {
          $depth--;
          $clean .= "  ";
          $index += 2;
        } else {
          $clean .= ($char eq "\n" ? "\n" : " ");
          $index++;
        }
      } elsif ($in_string) {
        $clean .= ($char eq "\n" ? "\n" : " ");
        if ($escaped) {
          $escaped = 0;
        } elsif ($char eq "\\") {
          $escaped = 1;
        } elsif ($char eq "\"") {
          $in_string = 0;
        }
        $index++;
      } elsif ($pair eq "/-") {
        $depth = 1;
        $clean .= "  ";
        $index += 2;
      } elsif ($pair eq "--") {
        $clean .= "  ";
        $index += 2;
        while ($index < length($source) && substr($source, $index, 1) ne "\n") {
          $clean .= " ";
          $index++;
        }
      } elsif ($char eq "\"") {
        $in_string = 1;
        $clean .= " ";
        $index++;
      } else {
        $clean .= $char;
        $index++;
      }
    }
    $_ = $clean;
  '
}

forbidden_pattern='\b(sorry|admit|sorryAx|axiom|opaque|unsafe|native_decide|bv_decide|Lean\.ofReduceBool)\b|\bpartial[[:space:]]+(def|theorem)\b|\bimplemented_by\b|@\[[[:space:]]*extern\b'
scan_failed=0

# Extra paths are scanned independently. They must never enlarge or
# relax the closed import graph checked above.
for source_path in "${boundary_sources[@]}" "${additional_sources[@]}"; do
  if ! stripped_source="$(strip_lean_comments_and_strings < "$source_path")"; then
    printf 'proof source stripping failed: %s\n' "$source_path" >&2
    exit 1
  fi
  search_status=0
  matches="$(printf '%s\n' "$stripped_source" | rg -n --pcre2 "$forbidden_pattern")" ||
    search_status=$?
  case "$search_status" in
    0)
      printf '%s\n%s\n' "forbidden proof escape in $source_path:" "$matches" >&2
      scan_failed=1
      ;;
    1) ;;
    *)
      printf 'proof source search failed: %s (status %s)\n' "$source_path" "$search_status" >&2
      exit 1
      ;;
  esac
done

if ((scan_failed != 0)); then
  exit 1
fi

printf 'proof source boundary: %d local modules; runtime glue excluded\n' \
  "${#boundary_sources[@]}"

if ((${#additional_sources[@]})); then
  printf 'additional Lean sources scanned: %d\n' "${#additional_sources[@]}"
fi

if ((scan_only != 0)); then
  printf '%s\n' 'proof boundary source scan passed (build and axiom query not run)'
  exit 0
fi

flock /tmp/lcc-wave134-build.lock \
  lake build LCC.Driver.Compiler LCC.Driver.Complements LCC.Driver.CompilerTrace

if ! actual="$(lake env lean -DwarningAsError=true tests/ProofBoundary.lean 2>&1)"; then
  printf '%s\n' "$actual" >&2
  exit 1
fi
printf '%s\n' "$actual"

expected="$(cat <<'EOF'
'LCC.Compiler.transf_c_program_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Compiler.separate_transf_c_program_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Complements.transf_c_program_preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.Complements.transf_c_program_is_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
'LCC.CompilerTrace.transf_c_program_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
EOF
)"

if [[ "$actual" != "$expected" ]]; then
  printf '%s\n' 'unexpected top-theorem axiom output' >&2
  diff -u <(printf '%s\n' "$expected") <(printf '%s\n' "$actual") >&2 || true
  exit 1
fi

printf '%s\n' 'proof boundary checks passed'
