# Wave 132: executable driver integration

The executable entry point now expands nested GNU response files before
configuration discovery and command-line parsing, matching the source
`lib/Commandline.ml` initialization order. Cycles and missing response files
produce diagnostics instead of being treated as source input names.

Configuration discovery now uses the executable's parent directory. A missing
explicit `-conf`, `-target`, or `COMPCERT_CONFIG` selection, and malformed
configuration files, fail instead of silently using x86-64 defaults. The
existing default fallback remains available only when no configuration is
found and none was selected explicitly. Loaded standard-header and library
path settings initialize the option state before command-line overrides.

`tests/driver-cli.sh` checks nested response files, cycle/missing-file errors,
explicit missing/malformed configurations, configured include paths, and
command-line overrides. All checks pass against the freshly built executable.
`tests/pipeline-smoke.sh` passes all typed dump stages, executable exit 42,
debug assembly acceptance, and failed-write receipts that preserve the
successful dump prefix while removing stale assembly.

The initial direct Lean check was blocked by missing dependency artifacts.
After integration, warning-as-error checks pass for LCCMain, FrontendHook,
Pipeline, and Parse. `lake build LCC lcc clightgen` passes 2,119 jobs.

The root import list now includes the existing FrontendHook, Pipeline and
Export.Runtime modules so an aggregate build checks their integration.
