# CommonOptions

`LCC.CommonOptions` ports `driver/CommonOptions.ml`.

The option specifications retain CompCert's exact and prefix patterns for
version, language-support, and general driver flags. Mutable `Clflags` refs
become an explicit `CommonOptions.State` containing `Clflags`, diagnostic
warning state, and a version-print request. `-std=` performs ASCII
case-folding, updates the C11-extension warning state, and returns a
structured error for unsupported standards; `-fall`/`-fnone`, all `-f`/`-fno-`
pairs, `-stdlib`, `-v`, and `-timings` are state-threaded as well.

Version actions record an explicit request for the eventual executable driver
instead of terminating the process inside the pure option layer. The module
remains outside `LCC.lean` until driver integration is coordinated.
