import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

source = pathlib.Path(sys.argv[1]).resolve()
work = pathlib.Path(sys.argv[2]).resolve()
work.mkdir(parents=True, exist_ok=True)
functions = "\n".join(re.findall(r"(?ms)^[a-z_]+\(\) \{\n.*?^\}", source.read_text()))
repo = work / "checkout" / "lean-c-compiler"
upstream = work / "upstream-tests"
installed = work / "installed"
artifacts = work / "receipt"
fake_bin = work / "fake-bin"
for directory in [repo / "tests/c", repo / "tools", repo / "docs", repo / "LCC/Cparser", upstream / "regression", upstream / "c", installed, artifacts / "metadata", artifacts / "logs", fake_bin]:
    directory.mkdir(parents=True, exist_ok=True)
for relative in ["lakefile.toml", "lean-toolchain", "docs/production-readiness.md", "tools/check-proof-boundary.sh", "tests/ProofBoundary.lean", "tests/probe.sh", "fixture"]:
    (repo / relative).write_text("fixture\n")
for number in range(1, 85):
    (repo / "tests/c" / f"{number:02}_fixture.c").write_text("int main(void) { return 0; }\n")
(repo / "tests/run.sh").write_text('if [ -n "${AUDIT_ENV_CHECK:-}" ]; then python3 "$AUDIT_ENV_CHECK" "$0" || exit; fi\nprintf "tests selected: 84\\n"\nexit "${CORPUS_STATUS:-0}"\n')
policy_suites = ["abi-smoke", "upstream-regression", "upstream-smoke", "debug-corpus", "negative-corpus", "interpreter-cli", "generated-c-smoke"]
for name in policy_suites:
    (repo / "tests" / f"{name}.sh").write_text('python3 "$AUDIT_ENV_CHECK" "$0"\n')
(repo / "tests/stdin-consumer.sh").write_text('cat >/dev/null\nprintf "stdin drained\\n"\n')
(repo / "tests/after-stdin.sh").write_text('touch "$AUDIT_ARTIFACTS/after-stdin-ran"\nprintf "second suite ran\\n"\n')
(repo / "tests/silent-suite.sh").write_text('true\n')
(repo / "tests/failed-suite.sh").write_text('printf "suite failed\\n"\nexit 63\n')
(repo / "tests/ledger-tamper.sh").write_text('printf "unexpected entry\\n" >> "$AUDIT_ARTIFACTS/metadata/regression-completed.txt"\nprintf "ledger tampered\\n"\n')
environment_check = work / "check-suite-environment.py"
environment_check.write_text(r'''
import json
import os
import pathlib
import sys

name = pathlib.Path(sys.argv[1]).stem
root = pathlib.Path(os.environ["AUDIT_REPO"])
expected = {
    "TEST_DIR": str(root / "tests/c"), "EXPECTED_CASES": "84",
    "TIMEOUT": "180", "TIMEOUT_KILL_AFTER": "5",
    "RUNTIME": str(root) + "/../runtime", "COMPCERT_RUNTIME": str(root) + "/../runtime",
    "COMPCERT_CONFIG": str(root) + "/../compcert.ini",
}
for variable in ["CC", "GCC", "GDB", "READELF", "OBJDUMP"]:
    assert variable not in os.environ, variable
if name == "run":
    expected["RUNTIMEOUT"] = "120"
else:
    for variable in ["RUNTIMEOUT", "ARTIFACTS", "ABI_SMOKE_WORK", "UPSTREAM_REGRESSION_WORK", "UPSTREAM_SMOKE_WORK", "EXPECTED_LCC_SHA256"]:
        assert variable not in os.environ, variable
    expected.update({
        "NEGATIVE_TIMEOUT": "15s", "NEGATIVE_KILL_AFTER": "2s", "INTERP_TIMEOUT": "30",
        "GENERATED_C_COMPILE_TIMEOUT": "180s", "GENERATED_C_RUNTIME_TIMEOUT": "20s",
        "GENERATED_C_KILL_AFTER": "5s", "GENERATED_C_SEED": "0x134056c0decafe",
        "DIAGNOSTICS_RUNTIME_CHECK": "1", "UPSTREAM_COMPCERT_CONFIG": str(root) + "/../compcert.ini",
        "LCC_HASH_MANIFEST": os.environ["AUDIT_ARTIFACTS"] + "/metadata/candidate-binaries.before.sha256",
    })
    for variable in ["TMPDIR", "ARTIFACT_ROOT"]:
        assert pathlib.Path(os.environ[variable]).is_relative_to(pathlib.Path(os.environ["AUDIT_ARTIFACTS"]) / "work/smoke"), variable
    runtime_default = {"abi-smoke": "30", "upstream-regression": "30", "upstream-smoke": "90", "debug-corpus": "120"}.get(name)
    print(f"runtime default retained: {runtime_default}")
for variable, value in expected.items():
    assert os.environ.get(variable) == value, (variable, os.environ.get(variable), value)
receipt = pathlib.Path(os.environ["AUDIT_ARTIFACTS"]) / "metadata" / f"environment-{name}.json"
receipt.write_text(json.dumps(expected, indent=2) + "\n")
print(f"suite environment verified: {name}")
''')
shutil.copyfile(source.parent / "build.sh", repo / "tools/build.sh")
(repo / "tools/build.sh").chmod(0o700)
for name in ["Parser_v_is_first_stable", "Parser_v_is_non_terminal_closed", "Parser_v_is_non_terminal_closed_0"]:
    imported = "Parser_v_is_non_terminal_closed_0" if name == "Parser_v_is_non_terminal_closed" else "Parser_auto"
    (repo / "LCC/Cparser" / f"{name}.lean").write_text(f"import LCC.Cparser.{imported}\n")
for path in [repo / ".lake/build/bin/lcc", repo / ".lake/build/bin/clightgen", repo.parent / "ccomp", repo.parent / "compcert.ini", repo.parent / "Makefile.config", repo.parent / "runtime/libcompcert.a", repo.parent / "runtime/include/stdarg.h", repo.parent / "cfrontend/Clight.vo", repo.parent / "clightgen", upstream / "fixture", upstream / "regression/Makefile", upstream / "regression/Runtest", installed / "bin/lcc", installed / "bin/clightgen", installed / "share/compcert.ini", installed / "lib/compcert/libcompcert.a", installed / "lib/compcert/include/stdarg.h"]:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("fixture\n")
for name in ["lake", "lean", "gcc", "ccomp", "readelf", "objdump", "coqc"]:
    executable = fake_bin / name
    executable.write_text("#!/usr/bin/env bash\nprintf 'fixture version\\n'\nif [ \"${FAULT:-}\" = \"" + name + "-version\" ]; then exit 87; fi\n")
    executable.chmod(0o700)
setup = r'''
set -uo pipefail
root="$AUDIT_REPO"
compcert_root="$AUDIT_REPO/.."
upstream_test_dir="$AUDIT_UPSTREAM"
runtime_dir="$compcert_root/runtime"
install_root="$AUDIT_INSTALLED"
artifact_dir="$AUDIT_ARTIFACTS"
config_file="$compcert_root/compcert.ini"
ccomp="$compcert_root/ccomp"
upstream_clightgen="$compcert_root/clightgen"
lake_bin="$AUDIT_BIN/lake"
approval_dir=
validation_mode=engineering
validation_lock_acquired=1
validation_lock="$artifact_dir/lock"
corpus_timeout=180
runtime_timeout=120
build_lock="$artifact_dir/build.lock"
export LEAN_NUM_THREADS=2
export LCC_BUILD_MEMORY_KIB=41943040
summary="$artifact_dir/gates.tsv"
overall_status=0
last_gate_status=0
finalized=0
require_command() { return 0; }
require_executable() { return 0; }
git() {
  case "$*" in
    *--show-toplevel*) printf '%s\n' "$root" ;;
    *rev-parse*) printf '%s\n' fixture-head ;;
    *status*) if [ "${FAULT:-}" = git-status ]; then return 89; fi ;;
    *diff*) return 0 ;;
    *ls-files*) printf 'fixture\0' ;;
    --version) printf 'fixture git version\n' ;;
    *) command git "$@" ;;
  esac
}
'''
environment = dict(os.environ, AUDIT_REPO=str(repo), AUDIT_UPSTREAM=str(upstream), AUDIT_INSTALLED=str(installed), AUDIT_ARTIFACTS=str(artifacts), AUDIT_BIN=str(fake_bin), PATH=str(fake_bin) + os.pathsep + os.environ["PATH"])
environment.pop("FAULT", None)
environment.pop("CORPUS_STATUS", None)
environment.pop("LCC_BUILD_MEMORY_KIB", None)
environment.pop("COQC", None)
environment.pop("AUDIT_ENV_CHECK", None)
adversarial_environment = r'''
export TEST_DIR=/alternate-84-corpus EXPECTED_CASES=1 TIMEOUT=99999 TIMEOUT_KILL_AFTER=99999 RUNTIMEOUT=99999
export NEGATIVE_TIMEOUT=99999 NEGATIVE_KILL_AFTER=99999 INTERP_TIMEOUT=99999
export GENERATED_C_COMPILE_TIMEOUT=99999 GENERATED_C_RUNTIME_TIMEOUT=99999 GENERATED_C_KILL_AFTER=99999 GENERATED_C_SEED=0
export COMPCERT_RUNTIME=/alternate-runtime CC=false GCC=false GDB=false READELF=false OBJDUMP=false
export ARTIFACTS=/unretained ABI_SMOKE_WORK=/unretained UPSTREAM_REGRESSION_WORK=/unretained UPSTREAM_SMOKE_WORK=/unretained
export EXPECTED_LCC_SHA256=incorrect LCC_HASH_MANIFEST=/unretained DIAGNOSTICS_RUNTIME_CHECK=0 UPSTREAM_COMPCERT_CONFIG=/alternate-config
export AUDIT_ENV_CHECK="$AUDIT_ENV_CHECK_PATH"
'''
cases = [
    ("corpus-control", "", "corpus_gate", True),
    ("corpus-command-failure", "export CORPUS_STATUS=62", "corpus_gate", False),
    ("corpus-tee-partial-receipt", "tee() { command tee \"$@\"; return 73; }", "corpus_gate", False),
    ("external-control-conditional", "write_tooling_inventory() { printf 'fixture tools\\n'; }", 'if write_external_integrity_manifest "$artifact_dir/metadata/external.test"; then exit 0; else exit 1; fi', True),
    ("external-git-failure-conditional", "write_tooling_inventory() { printf 'fixture tools\\n'; }; git() { if [[ \"$*\" == *rev-parse* ]]; then printf 'partial-head\\n'; return 82; fi; printf 'fixture\\0'; }", 'if write_external_integrity_manifest "$artifact_dir/metadata/external.test"; then exit 0; else exit 1; fi', False),
    ("external-fixed-hash-failure-conditional", "write_tooling_inventory() { printf 'fixture tools\\n'; }; sha256sum() { if [[ \"$*\" == *libcompcert.a* ]]; then command sha256sum \"$@\"; return 83; fi; command sha256sum \"$@\"; }", 'if write_external_integrity_manifest "$artifact_dir/metadata/external.test"; then exit 0; else exit 1; fi', False),
    ("external-header-find-failure-conditional", "write_tooling_inventory() { printf 'fixture tools\\n'; }; find() { command find \"$@\"; return 84; }", 'if write_external_integrity_manifest "$artifact_dir/metadata/external.test"; then exit 0; else exit 1; fi', False),
    ("external-tracked-hash-failure-conditional", "write_tooling_inventory() { printf 'fixture tools\\n'; }; git() { if [[ \"$*\" == *ls-files* ]]; then printf 'fixture\\0'; return 85; fi; printf 'fixture-head\\n'; }", 'if write_external_integrity_manifest "$artifact_dir/metadata/external.test"; then exit 0; else exit 1; fi', False),
    ("preflight-control", 'ccomp="$AUDIT_BIN/ccomp"', "preflight_gate", True),
    ("preflight-lake-version-failure", 'ccomp="$AUDIT_BIN/ccomp"; export FAULT=lake-version', "preflight_gate", False),
    ("preflight-gcc-version-failure", 'ccomp="$AUDIT_BIN/ccomp"; export FAULT=gcc-version', "preflight_gate", False),
    ("preflight-ccomp-version-failure", 'ccomp="$AUDIT_BIN/ccomp"; export FAULT=ccomp-version', "preflight_gate", False),
    ("preflight-partial-discovery", 'ccomp="$AUDIT_BIN/ccomp"; discover_regression_scripts() { printf "tests/probe.sh\\n"; return 86; }', "preflight_gate", False),
    ("preflight-corpus-find-failure", 'ccomp="$AUDIT_BIN/ccomp"; find() { command find "$@"; if [[ "$*" == *tests/c* ]]; then return 88; fi; }', "preflight_gate", False),
    ("preflight-upstream-head-failure", 'ccomp="$AUDIT_BIN/ccomp"; git() { case "$*" in *rev-parse*) printf "fixture-head\\n"; return 89;; *ls-files*) printf "fixture\\0";; *status*) return 0;; --version) printf "fixture version\\n";; esac; }', "preflight_gate", False),
    ("preflight-upstream-status-failure", 'ccomp="$AUDIT_BIN/ccomp"; git() { case "$*" in *rev-parse*) printf "fixture-head\\n";; *ls-files*) printf "fixture\\0";; *status*) return 89;; --version) printf "fixture version\\n";; esac; }', "preflight_gate", False),
    ("preflight-path-resolution-failure", 'ccomp="$AUDIT_BIN/ccomp"; realpath() { command realpath "$@"; return 90; }', "preflight_gate", False),
    ("tool-path-resolution-failure", 'realpath() { command realpath "$@"; return 90; }', 'if hash_resolved_tool /usr/bin/true; then exit 0; else exit 1; fi', False),
    ("tool-config-read-failure", 'sed() { printf "/usr/bin/true\\n"; return 91; }; hash_resolved_tool() { return 0; }; lean() { printf "/fixture/prefix\\n"; }; gcc() { printf "/usr/bin/true\\n"; }', 'if write_tooling_inventory; then exit 0; else exit 1; fi', False),
    ("summary-write-failure", 'summary=/dev/full', 'run_gate fake-success true; test "$overall_status" -eq 0 && test "$last_gate_status" -eq 0', False),
    ("result-timestamp-failure", 'date() { printf "incomplete-date\\n"; return 92; }', 'if write_release_result; then exit 0; else exit 1; fi', False),
    ("finalize-timestamp-failure", 'date() { printf "incomplete-date\\n"; return 92; }', 'finalize 0', False),
    ("receipt-control", "", 'run_gate corpus corpus_gate; finalize "$overall_status"', True),
    ("receipt-corpus-tee-failure", 'tee() { command tee "$@"; if [[ "$*" == *metadata/corpus.log* ]]; then return 73; fi; }', 'run_gate corpus corpus_gate; finalize "$overall_status"', False),
    ("receipt-summary-write-failure", 'summary=/dev/full', 'run_gate corpus corpus_gate; finalize "$overall_status"', False),
    ("build-wrapper-control", "", 'build_gate; test -s "$artifact_dir/metadata/parser-validator-inventory.txt"; test -s "$artifact_dir/metadata/candidate-binaries.before.sha256"', True),
    ("build-wrapper-job-failure", "export FAULT=lake-version", 'build_gate', False),
    ("preflight-invalid-threads", 'ccomp="$AUDIT_BIN/ccomp"; LEAN_NUM_THREADS=0', 'preflight_gate', False),
    ("preflight-invalid-memory", 'ccomp="$AUDIT_BIN/ccomp"; LCC_BUILD_MEMORY_KIB=unlimited', 'preflight_gate', False),
    ("provenance-control", "write_tooling_inventory() { printf 'fixture tools\\n'; }", "provenance_gate", True),
    ("provenance-status-query-failure", "write_tooling_inventory() { printf 'fixture tools\\n'; }; export FAULT=git-status", "provenance_gate", False),
    ("integrity-control", "write_tooling_inventory() { printf 'fixture tools\\n'; }", 'provenance_gate; write_candidate_binary_manifest "$artifact_dir/metadata/candidate-binaries.before.sha256"; integrity_gate', True),
    ("integrity-status-query-failure", "write_tooling_inventory() { printf 'fixture tools\\n'; }", 'provenance_gate; write_candidate_binary_manifest "$artifact_dir/metadata/candidate-binaries.before.sha256"; export FAULT=git-status; integrity_gate', False),
    ("receipt-gate-clock-failure", 'date() { if [ "$*" = +%s ]; then return 92; fi; command date "$@"; }', 'run_gate corpus corpus_gate; finalize "$overall_status"', False),
    ("receipt-outer-tee-failure", 'tee() { command tee "$@"; if [[ "$*" == *logs/corpus.log* ]]; then return 73; fi; }', 'run_gate corpus corpus_gate; finalize "$overall_status"', False),
    ("receipt-source-collection-failure", 'write_source_manifest() { printf "partial manifest\\n" > "$1"; return 83; }', 'run_gate corpus corpus_gate; finalize "$overall_status"', False),
    ("receipt-manifest-rename-failure", 'mv() { if [ ! -e "$artifact_dir/rename-failed" ]; then touch "$artifact_dir/rename-failed"; return 93; fi; command mv "$@"; }', 'run_gate corpus corpus_gate; finalize "$overall_status"', False),
    ("receipt-approval-traversal-failure", 'approval_dir="$artifact_dir/approvals"; mkdir -p "$approval_dir"; find() { command find "$@"; if [ "$1" = "$approval_dir" ]; then return 84; fi; }', 'run_gate corpus corpus_gate; finalize "$overall_status"', False),
    ("corpus-adversarial-environment", adversarial_environment, 'corpus_gate', True),
    ("smoke-adversarial-environment", adversarial_environment, 'printf "%s\\n" tests/abi-smoke.sh tests/upstream-regression.sh tests/upstream-smoke.sh tests/debug-corpus.sh tests/negative-corpus.sh tests/interpreter-cli.sh tests/generated-c-smoke.sh > "$artifact_dir/metadata/regression-inventory.txt"; smoke_gate', True),
    ("smoke-stdin-consumer", "", 'printf "%s\\n" tests/stdin-consumer.sh tests/after-stdin.sh > "$artifact_dir/metadata/regression-inventory.txt"; smoke_gate; test -f "$artifact_dir/after-stdin-ran"; cmp "$artifact_dir/metadata/regression-inventory.txt" "$artifact_dir/metadata/regression-completed.txt"', True),
    ("smoke-empty-inventory", "", ': > "$artifact_dir/metadata/regression-inventory.txt"; smoke_gate', False),
    ("smoke-blank-inventory-entry", "", 'printf "%s\\n" tests/stdin-consumer.sh "" > "$artifact_dir/metadata/regression-inventory.txt"; smoke_gate', False),
    ("smoke-missing-inventory", "", 'smoke_gate', False),
    ("smoke-silent-suite", "", 'printf "%s\\n" tests/silent-suite.sh > "$artifact_dir/metadata/regression-inventory.txt"; smoke_gate', False),
    ("smoke-failed-suite", "", 'printf "%s\\n" tests/failed-suite.sh > "$artifact_dir/metadata/regression-inventory.txt"; smoke_gate', False),
    ("smoke-tampered-completion-ledger", "", 'printf "%s\\n" tests/ledger-tamper.sh > "$artifact_dir/metadata/regression-inventory.txt"; smoke_gate', False),
    ("preflight-coqc-selector-control", 'ccomp="$AUDIT_BIN/ccomp"; export COQC="$AUDIT_BIN/coqc"', 'preflight_gate && grep -Fq "$COQC" "$artifact_dir/metadata/coq-tool.sha256"', True),
    ("preflight-coqc-selector-other-failure", 'ccomp="$AUDIT_BIN/ccomp"; export COQC="$AUDIT_BIN/coqc"; LEAN_NUM_THREADS=0', 'preflight_gate && grep -Fq "$COQC" "$artifact_dir/metadata/coq-tool.sha256"', False),
    ("preflight-invalid-coqc-selector", 'ccomp="$AUDIT_BIN/ccomp"; export COQC="$AUDIT_BIN/nonexistent-coqc"', 'preflight_gate', False),
]
results = []
for name, injection, invocation, expected_success in cases:
    case_artifacts = work / "receipts" / name
    for directory in [case_artifacts / "metadata", case_artifacts / "logs", case_artifacts / "work"]:
        directory.mkdir(parents=True, exist_ok=True)
    case_environment = dict(environment, AUDIT_ARTIFACTS=str(case_artifacts), AUDIT_ENV_CHECK_PATH=str(environment_check))
    command = functions + "\n" + setup + "\n" + injection + "\n" + invocation + "\n"
    completed = subprocess.run(["bash", "-c", command], env=case_environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=15)
    (work / f"{name}.log").write_text(completed.stdout)
    passed = (completed.returncode == 0) == expected_success
    if name.startswith("receipt-"):
        expected_result = "PASS" if expected_success else "FAIL"
        result_path = case_artifacts / "release-result.txt"
        passed = passed and result_path.is_file() and f"result={expected_result}\n" in result_path.read_text()
        manifest_check = subprocess.run(["sha256sum", "-c", str(case_artifacts / "artifacts.sha256")], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (work / f"{name}.manifest-check.log").write_text(manifest_check.stdout)
        passed = passed and manifest_check.returncode == 0
    results.append({"case": name, "exit_status": completed.returncode, "expected_success": expected_success, "regression_passed": passed})
    print(f"{'PASS' if passed else 'FAIL'} {name}: status={completed.returncode}")
(work / "results.json").write_text(json.dumps(results, indent=2) + "\n")
print(f"release validator selftest: {sum(result['regression_passed'] for result in results)}/{len(results)} passed")
sys.exit(0 if all(result["regression_passed"] for result in results) else 1)
