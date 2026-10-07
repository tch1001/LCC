# Wave 134 — Packaging

## Scope

Provide staged and relocatable x86-64 Linux installation of the already-built
`lcc` and `clightgen` executables, the CompCert runtime archive, standard
headers, and configuration without downloads or host-system installation.

## Changes

- Added `tools/install.sh` with `DESTDIR`/`--destdir`, `PREFIX`/`--prefix`,
  path-space handling, optional stripping, tracked-upgrade conflict checks,
  checksum-guarded `--uninstall` behavior, and explicit x86-64 ELF/upstream
  target validation.
- Installed only binary/runtime/configuration resources. No upstream CompCert
  source is included. The upstream `LICENSE` is installed as
  `share/lcc/LICENSE.CompCert`.
- Added `tools/package.sh`, which stages through the installer and emits a
  deterministic `tar.gz` plus SHA-256 receipt. Packaging requires an explicit
  `--accept-compcert-license` acknowledgement.
- Added `tests/install-smoke.sh` for a path-with-spaces staged installation,
  executable-relative configuration discovery, actual compile/link/run,
  staged `clightgen`, absence of upstream absolute paths, conflict refusal,
  modified-file uninstall retention, complete uninstall, archive
  reproducibility, extraction, and relocated compilation.

## Configuration discovery

No `Configuration.lean` edit was needed. Its existing search order checks
`<executable-dir>/../share/compcert.ini`; the generated configuration then
resolves `stdlib_path=../lib/compcert` relative to the configuration directory.
This yields a relocatable `bin`, `share`, and `lib/compcert` tree, including
when the prefix and staging root contain spaces.

## Licensing prerequisite

The executables are derived from CompCert and remain governed by the license
in the upstream checkout. Anyone distributing an archive must review that
license and have rights for the intended use; the non-commercial terms apply
unless the distributor has a separate applicable agreement. The runtime files
have the BSD licensing treatment described inside that same license. These
scripts do not alter license text or grant additional rights.

## Validation

- `bash -n tools/install.sh tools/package.sh tests/install-smoke.sh` — passed.
- `git diff --check` — passed for the shared worktree at validation time.
- `tests/install-smoke.sh` — passed. This test performed two actual staged
  hello-world compilations and executions (exit status 42), one staged
  `clightgen` export, modified-file-safe uninstall/retry, untracked-file
  conflict refusal, two deterministic package builds compared byte-for-byte,
  SHA-256 verification, extraction, and compilation from the extracted tree.
- `flock /tmp/lcc-wave134-build.lock lake build lcc clightgen` — attempted but
  blocked by concurrent unrelated edits: `LCC/Lib/FSetAVLplus.lean` had proof
  errors and `LCC/Cparser/Lexer.lean` had a failing tokenizer guard. Packaging
  validation used the existing executable artifacts; no Lean module was
  changed by this topic.
- `shellcheck` was unavailable; Bash syntax checking and runtime tests passed.

## Remaining gaps and prerequisites

- The package intentionally does not bundle a C toolchain or libc. Runtime use
  requires compatible x86-64 Linux/glibc plus GNU `gcc`/binutils as selected by
  `compcert.ini`.
- Re-run the serialized `lake build lcc clightgen` after the unrelated shared
  worktree failures are resolved, then rerun `tests/install-smoke.sh` so the
  package test covers freshly rebuilt executables.
- These tests establish the staged layout, relocation behavior, and exercised
  hello-world path; they are not a general production-readiness claim.
