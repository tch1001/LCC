# Configuration

`LCC.Driver.Configuration` ports the executable configuration layer from
`driver/Configuration.ml`.

## Covered surface

- explicit target/toolchain configuration, including preprocessor, assembler,
  linker, runtime-library, CFI, PIC, ABI, endianness, and response-file data;
- generated x86-64 GNU/Linux defaults matching this checkout's
  `compcert.ini`/`Makefile.config`;
- validation of required strings, lists, booleans, architectures, and
  response-file styles from a `Readconfig.Table`;
- relative tool and runtime-library path resolution against the ini directory;
- argv `-conf`/`-target` lookup, `COMPCERT_CONFIG` override, candidate search
  order, first-existing-file selection, and loading through `Readconfig`.

The process-global OCaml constants become `Configuration.Config`; pure
conversion is exposed by `fromTable`, while `loadFile` and `loadLocated` keep
filesystem effects explicit. The module remains standalone until assembler,
linker, and driver integration is coordinated.
