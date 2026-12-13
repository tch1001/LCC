import LCC.Driver.Target

open LCC LCC.Configuration

#print axioms LCC.Target.ofKey_iff
#print axioms LCC.Target.parse_iff
#print axioms LCC.Target.aliases_unique
#print axioms LCC.Configuration.validateRequest_iff

#guard Target.parse? "arm-linux" == some (.arm .armv7a false .hardfloat)
#guard Target.parse? "armebv6t2-eabi" == some (.arm .armv6t2 true .eabi)
#guard Target.parse? "armv7m-hf" == some (.arm .armv7m false .hardfloat)
#guard Target.parse? "powerpc64-eabi-diab" == some (.powerpc .ppc64 .diab)
#guard Target.parse? "ppc-eabi" == some (.powerpc .ppc32 .eabi)
#guard Target.parse? "e5500-linux" == some (.powerpc .e5500 .linux)
#guard Target.parse? "arm64-macosx" == some (.aarch64 .macos)
#guard Target.parse? "ia32-bsd" == some (.x86_32 .bsd)
#guard Target.parse? "amd64-cygwin" == some (.x86_64 .cygwin)
#guard Target.parse? "riscv32-linux" == some .rv32
#guard Target.parse? "rv64-linux" == some .rv64
#guard (Target.parse? "rv64-macos").isNone
#guard (Target.parse? "i386-cygwin").isNone
#guard (Target.parse? "x86_64-linux-extra").isNone
#guard (Target.parse? "").isNone
#guard defaultConfig.target? == some Target.built
#guard ({ defaultConfig with arch := "riscV" } : Config).target? == some .rv64
#guard ({ defaultConfig with arch := "riscV", model := "32" } : Config).target? == some .rv32
#guard ({ defaultConfig with arch := "riscV", isBigEndian := true } : Config).target?.isNone
#guard ({ defaultConfig with model := "32" } : Config).target?.isNone
#guard ({ defaultConfig with system := "macos" } : Config).target?.isNone
#guard ({ defaultConfig with arch := "arm", model := "armv7r",
                             abi := "hardfloat", isBigEndian := true } : Config).target? ==
  some (.arm .armv7r true .hardfloat)
#guard ({ defaultConfig with arch := "powerpc", model := "e5500", system := "diab",
                             abi := "eabi", isBigEndian := true } : Config).target? ==
  some (.powerpc .e5500 .diab)

private def accepts (c : Config) (n : Option String) :=
  match validateRequest c n with | .ok () => true | .error _ => false

#guard accepts defaultConfig none
#guard accepts defaultConfig (some "amd64-linux")
#guard !accepts defaultConfig (some "riscv64-linux")
#guard !accepts defaultConfig (some "unknown")
#guard !accepts { defaultConfig with arch := "riscV" } (some "rv64-linux")
#guard Target.all.all fun t =>
  let k := t.key
  let c : Config := { defaultConfig with arch := k.arch, model := k.model, abi := k.abi,
                                         system := k.system, isBigEndian := k.isBigEndian }
  c.target? == some t && t.names.all fun s => accepts c (some s) == (t == Target.built)
