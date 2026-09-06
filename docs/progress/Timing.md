# Driver Timing

`LCC.Timing` ports `driver/Timing.ml`. Timers are stored in an explicit
`TimingState`, and `TimingM` wraps `IO` computations so elapsed time is
recorded even when the wrapped command fails.

Lean uses its monotonic millisecond clock; output is rendered in the same
seconds-plus-name format as CompCert. The module is standalone and remains
outside `LCC.lean` pending driver integration.
