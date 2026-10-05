# Driver Timing

`LCC.Timing` ports `driver/Timing.ml`. Timers are stored in an explicit,
safely scoped `IO.Ref TimingState`; this retains updates when a timed action
throws and an enclosing action catches it, matching OCaml's global reference.
`time`/`time2`/`time3`/`time_coq` cover pure extracted functions, with named
`IO` variants for effectful Lean driver actions.

Measurements use process user plus system CPU time rather than wall time,
matching `Sys.time`, at the millisecond resolution exposed by Lean/libuv.
Output reproduces `%7.2fs  %s`, including nearest-even centisecond rounding,
padding, accumulation, and first-use ordering. `runAndPrint` is the explicit
scope-safe counterpart of OCaml's global `at_exit print_timers`; driver call
sites must opt into it because this standalone module does not register a
process-global exit callback.
