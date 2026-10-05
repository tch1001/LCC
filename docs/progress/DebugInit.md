# `LCC/Driver/DebugInit.lean`

Ports the flag and implementation-selection part of `debug/DebugInit.ml`.
`-g`, `-g0` through `-g3`, and GNU `-gdwarf-2`/`-gdwarf-3` preserve their
CompCert state transitions. `Implementation` makes the selected debug
backend (`none`, GNU, or Diab) explicit through source-shaped `init_debug`,
`init_none`, and `init`; the default toolchain choice comes from
`Configuration.gnu_toolchain`. Installation of the concrete GNU/Diab DWARF
callback records remains a separate debug-runtime concern shared with the
frontend debug hooks.

Verification:

- `lake build LCC.Driver.DebugInit`
- `lake env lean -DwarningAsError=true LCC/Driver/DebugInit.lean`
- focused guards for every `-g` depth, `-g0` state preservation, DWARF
  versions, non-GNU rejection, exact help text, and GNU/Diab/disabled
  selection
