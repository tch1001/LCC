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

The configuration path is now total: directory extraction is a structural
character-list walk, and first-existing candidate selection is a structural
IO list walk. Path resolution, candidate order, and the pure table conversion
are unchanged.

Directory extraction also matches OCaml `Filename.dirname` for ordinary,
root, and trailing-separator paths: separators are not retained in
`iniDir`, while the root directory remains `/`.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Driver/Configuration.lean
```
