/-
  CompCert 3.17 configure names and generated .ini machine fields.
  Recognizing a target does not enable host tools or code generation for it.
-/
import LCC.Target.Spec

namespace LCC.Target

/-- Exactly the fields used by Configuration.validateTarget. -/
structure Key where
  arch : String
  model : String
  abi : String
  system : String
  isBigEndian : Bool
  deriving Repr, DecidableEq

def ArmModel.name : ArmModel → String
  | .armv6 => "armv6"
  | .armv6t2 => "armv6t2"
  | .armv7a => "armv7a"
  | .armv7r => "armv7r"
  | .armv7m => "armv7m"

def PpcModel.name : PpcModel → String
  | .ppc32 => "ppc32"
  | .ppc64 => "ppc64"
  | .e5500 => "e5500"

def key : Target → Key
  | .arm model big abi =>
    ⟨"arm", model.name, if abi = .eabi then "eabi" else "hardfloat", "linux", big⟩
  | .powerpc model os =>
    ⟨"powerpc", model.name, if os = .linux then "linux" else "eabi",
      if os = .diab then "diab" else "linux", true⟩
  | .x86_32 os =>
    ⟨"x86", "32sse2", "standard", if os = .linux then "linux" else "bsd", false⟩
  | .x86_64 os =>
    ⟨"x86", "64", if os = .macos then "macos" else "standard",
      match os with
      | .linux => "linux" | .bsd => "bsd" | .macos => "macos" | .cygwin => "cygwin", false⟩
  | .rv32 => ⟨"riscV", "32", "standard", "linux", false⟩
  | .rv64 => ⟨"riscV", "64", "standard", "linux", false⟩
  | .aarch64 .linux => ⟨"aarch64", "default", "standard", "linux", false⟩
  | .aarch64 .macos => ⟨"aarch64", "default", "apple", "macos", false⟩

theorem key_endian (t : Target) : t.key.isBigEndian = t.big_endian := by
  cases t <;> first | rfl | rename_i os; cases os <;> rfl

/-- Lookup is by exact tuple equality. An unknown model, ABI, OS or byte
    order fails even if the architecture name is valid. -/
def ofKey? (k : Key) : Option Target := all.find? (fun t => t.key == k)

set_option maxHeartbeats 800000 in
theorem ofKey_key (t : Target) : ofKey? t.key = some t := by
  cases t with
  | arm m e a => cases m <;> cases e <;> cases a <;> decide
  | powerpc m s => cases m <;> cases s <;> decide
  | x86_32 s | x86_64 s | aarch64 s => cases s <;> decide
  | rv32 | rv64 => decide

theorem ofKey_iff {t : Target} {k : Key} : ofKey? k = some t ↔ t.key = k := by
  constructor
  · intro h
    exact eq_of_beq (List.find?_some (p := fun x : Target => x.key == k) h)
  · rintro rfl
    exact ofKey_key t

theorem key_injective {t u : Target} (h : t.key = u.key) : t = u := by
  exact Option.some.inj ((ofKey_key t).symm.trans (h ▸ ofKey_key u))

private def armPrefix (big : Bool) : String := if big then "armeb" else "arm"

private def prefixes : Target → String × List String
  | .arm model big _ =>
    let p := armPrefix big
    match model with
    | .armv6 => (p ++ "v6", [])
    | .armv6t2 => (p ++ "v6t2", [])
    | .armv7a => (p ++ "v7a", [p])
    | .armv7r => (p ++ "v7r", [])
    | .armv7m => (p ++ "v7m", [])
  | .powerpc .ppc32 _ => ("ppc", ["powerpc"])
  | .powerpc .ppc64 _ => ("ppc64", ["powerpc64"])
  | .powerpc .e5500 _ => ("e5500", [])
  | .x86_32 _ => ("x86_32", ["ia32", "i386"])
  | .x86_64 _ => ("x86_64", ["amd64"])
  | .rv32 => ("rv32", ["riscv32"])
  | .rv64 => ("rv64", ["riscv64"])
  | .aarch64 _ => ("aarch64", ["arm64"])

private def suffixes : Target → String × List String
  | .arm _ _ .eabi | .powerpc _ .eabi => ("eabi", [])
  | .arm _ _ .hardfloat => ("linux", ["eabihf", "hf", "hardfloat"])
  | .powerpc _ .diab => ("eabi-diab", [])
  | .x86_32 .bsd | .x86_64 .bsd => ("bsd", [])
  | .x86_64 .macos | .aarch64 .macos => ("macos", ["macosx"])
  | .x86_64 .cygwin => ("cygwin", [])
  | .powerpc _ .linux | .x86_32 .linux | .x86_64 .linux | .aarch64 .linux
  | .rv32 | .rv64 => ("linux", [])

def name (t : Target) : String := t.prefixes.1 ++ "-" ++ t.suffixes.1

/-- Accepted spellings, including configure aliases. Manual configurations
    and arbitrary RISC-V suffixes are excluded. -/
def names (t : Target) : List String :=
  let (p, ps) := t.prefixes
  let (s, ss) := t.suffixes
  (p :: ps).flatMap fun a => (s :: ss).map fun b => a ++ "-" ++ b

def parse? (s : String) : Option Target :=
  all.find? (fun t => t.names.contains s)

theorem name_mem (t : Target) : t.name ∈ t.names := by
  simp [names, name]

set_option maxHeartbeats 2500000 in
private theorem names_roundtrip (t : Target) :
    t.names.all (fun s => parse? s == some t) = true := by
  cases t with
  | arm m e a => cases m <;> cases e <;> cases a <;> decide
  | powerpc m s => cases m <;> cases s <;> decide
  | x86_32 s | x86_64 s | aarch64 s => cases s <;> decide
  | rv32 | rv64 => decide

/-- No spelling is ambiguous. Both directions hold for every input string. -/
theorem parse_iff {s : String} {t : Target} : parse? s = some t ↔ s ∈ t.names := by
  constructor
  · intro h
    exact List.contains_iff_mem.mp (List.find?_some (p := fun x : Target => x.names.contains s) h)
  · intro h
    exact eq_of_beq (List.all_eq_true.mp (names_roundtrip t) s h)

theorem parse_name (t : Target) : parse? t.name = some t :=
  parse_iff.mpr (name_mem t)

theorem aliases_unique {s : String} {t u : Target} (ht : s ∈ t.names) (hu : s ∈ u.names) :
    t = u := Option.some.inj ((parse_iff.mpr ht).symm.trans (parse_iff.mpr hu))

end LCC.Target
