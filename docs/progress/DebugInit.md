# `LCC/Driver/DebugInit.lean`

Ports the flag and implementation-selection part of `debug/DebugInit.ml`.
`-g`, `-g0` through `-g3`, and GNU `-gdwarf-2`/`-gdwarf-3` preserve their
CompCert state transitions. `Implementation` makes the selected debug
backend (`none`, GNU, or Diab) explicit; installation of the eventual DWARF
callbacks remains a separate debug-runtime concern.

Verification:

- `lake build LCC.Driver.DebugInit`
- `lake env lean -DwarningAsError=true LCC/Driver/DebugInit.lean`
- focused guards for GNU/Diab/disabled selection and action cardinality
