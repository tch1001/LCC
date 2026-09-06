# Linker

`LCC.Linker` ports `driver/Linker.ml`.

The linker action specification covers library/search paths, startup and
standard-library switches, PIE/shared/static flags, command files, GNU/Diab
forwarding options, comma-expanded `-WUl,` arguments, and undefined symbols.
Deferred arguments use the existing explicit `Driveraux.ActionState`,
preserving source order. `linker_command` is pure; `linker` performs the
configured external command and reports failure through `IO`.

The generated help text also preserves CompCert's `-nostartfiles` wording,
including the fact that it suppresses standard libraries as well as startup
files.
