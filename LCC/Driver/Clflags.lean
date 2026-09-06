/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Clflags.ml` (command-line flags) and the handful of
  `driver/Configuration.ml` constants the flags and heuristics read.

  UNVERIFIED GLUE.  CompCert keeps every flag in a global `ref`; the Lean port
  packages them in the immutable record `Clflags` with `defaultFlags` carrying
  CompCert's initial values (specialised to the LCC target: x86-64, ELF/Linux,
  standard ABI).  Heuristics that read `!Clflags.option_x` take a `Clflags`
  argument instead; the default typeclass instances use `defaultFlags`.

  The `CompilerOptions` instance (the constructive form of the extraction
  bindings in `extraction/extraction.v`, "Compopts" section) also lives here.
-/
import LCC.Driver.Compopts

namespace LCC

/-! ## `driver/Configuration.ml` (target-specific constants) -/

namespace Configuration

/-- `Configuration.arch`. -/
def arch : String := "x86"

/-- `Configuration.model`. -/
def model : String := "64"

/-- `Configuration.abi`. -/
def abi : String := "standard"

/-- `Configuration.system`. -/
def system : String := "linux"

/-- `Configuration.pic_supported` (`PIC_SUPPORTED=true` in `Makefile.config`). -/
def pic_supported : Bool := true

/-- `Configuration.has_standard_headers`. -/
def has_standard_headers : Bool := true

/-- `Configuration.stdlib_path` (`LIBDIR` in `Makefile.config`). -/
def stdlib_path : String := "/usr/local/lib/compcert"

end Configuration

/-! ## `driver/Clflags.ml` -/

/-- The command-line flag record.  Field names keep the full OCaml names
    (including the `option_` prefix) so that grepping for the OCaml name finds
    the Lean field. -/
structure Clflags : Type where
  /-- `Clflags.prepro_options`. -/
  prepro_options : List String := []
  /-- `Clflags.linker_options`. -/
  linker_options : List String := []
  /-- `Clflags.assembler_options`. -/
  assembler_options : List String := []
  /-- `Clflags.option_flongdouble`. -/
  option_flongdouble : Bool := false
  /-- `Clflags.option_fstruct_passing`. -/
  option_fstruct_passing : Bool := false
  /-- `Clflags.option_fvararg_calls`. -/
  option_fvararg_calls : Bool := true
  /-- `Clflags.option_funprototyped`. -/
  option_funprototyped : Bool := true
  /-- `Clflags.option_fpacked_structs`. -/
  option_fpacked_structs : Bool := false
  /-- `Clflags.option_funstructured_switch`. -/
  option_funstructured_switch : Bool := false
  /-- `Clflags.option_ffpu`. -/
  option_ffpu : Bool := true
  /-- `Clflags.option_fpic`. -/
  option_fpic : Bool := false
  /-- `Clflags.option_fpie` (defaults to `Configuration.pic_supported`). -/
  option_fpie : Bool := Configuration.pic_supported
  /-- `Clflags.option_ffloatconstprop` (0, 1, or 2). -/
  option_ffloatconstprop : Nat := 2
  /-- `Clflags.option_ftailcalls`. -/
  option_ftailcalls : Bool := true
  /-- `Clflags.option_fconstprop`. -/
  option_fconstprop : Bool := true
  /-- `Clflags.option_fcse`. -/
  option_fcse : Bool := true
  /-- `Clflags.option_fredundancy`. -/
  option_fredundancy : Bool := true
  /-- `Clflags.option_fifconversion`. -/
  option_fifconversion : Bool := true
  /-- `Clflags.option_Obranchless`. -/
  option_Obranchless : Bool := false
  /-- `Clflags.option_falignfunctions`. -/
  option_falignfunctions : Option Nat := none
  /-- `Clflags.option_falignbranchtargets`. -/
  option_falignbranchtargets : Nat := 0
  /-- `Clflags.option_faligncondbranchs`. -/
  option_faligncondbranchs : Nat := 0
  /-- `Clflags.option_finline_asm`. -/
  option_finline_asm : Bool := false
  /-- `Clflags.option_fcommon`. -/
  option_fcommon : Bool := true
  /-- `Clflags.option_mthumb` (`Configuration.model = "armv7m"`). -/
  option_mthumb : Bool := Configuration.model = "armv7m"
  /-- `Clflags.option_Osize`. -/
  option_Osize : Bool := false
  /-- `Clflags.option_finline`. -/
  option_finline : Bool := true
  /-- `Clflags.option_finline_functions_called_once`. -/
  option_finline_functions_called_once : Bool := true
  /-- `Clflags.option_dprepro`. -/
  option_dprepro : Bool := false
  /-- `Clflags.option_dparse`. -/
  option_dparse : Bool := false
  /-- `Clflags.option_dcmedium`. -/
  option_dcmedium : Bool := false
  /-- `Clflags.option_dclight`. -/
  option_dclight : Bool := false
  /-- `Clflags.option_dcminor`. -/
  option_dcminor : Bool := false
  /-- `Clflags.option_drtl`. -/
  option_drtl : Bool := false
  /-- `Clflags.option_dltl`. -/
  option_dltl : Bool := false
  /-- `Clflags.option_dalloctrace`. -/
  option_dalloctrace : Bool := false
  /-- `Clflags.option_dmach`. -/
  option_dmach : Bool := false
  /-- `Clflags.option_dasm`. -/
  option_dasm : Bool := false
  /-- `Clflags.option_sdump`. -/
  option_sdump : Bool := false
  /-- `Clflags.option_g`. -/
  option_g : Bool := false
  /-- `Clflags.option_gdwarf` (2 on `diab`, 3 elsewhere). -/
  option_gdwarf : Nat := if Configuration.system = "diab" then 2 else 3
  /-- `Clflags.option_gdepth`. -/
  option_gdepth : Nat := 3
  /-- `Clflags.option_o`. -/
  option_o : Option String := none
  /-- `Clflags.option_E`. -/
  option_E : Bool := false
  /-- `Clflags.option_S`. -/
  option_S : Bool := false
  /-- `Clflags.option_c`. -/
  option_c : Bool := false
  /-- `Clflags.option_v`. -/
  option_v : Bool := false
  /-- `Clflags.option_interp`. -/
  option_interp : Bool := false
  /-- `Clflags.option_small_data` (8 on PowerPC/EABI/Diab, 0 elsewhere). -/
  option_small_data : Nat :=
    if Configuration.arch = "powerpc" ∧ Configuration.abi = "eabi" ∧
        Configuration.system = "diab" then 8 else 0
  /-- `Clflags.option_small_const` (initialised from `option_small_data`). -/
  option_small_const : Nat :=
    if Configuration.arch = "powerpc" ∧ Configuration.abi = "eabi" ∧
        Configuration.system = "diab" then 8 else 0
  /-- `Clflags.option_timings`. -/
  option_timings : Bool := false
  /-- `Clflags.option_std`. -/
  option_std : String := "c99"
  /-- `Clflags.stdlib_path`. -/
  stdlib_path : String := Configuration.stdlib_path
  /-- `Clflags.use_standard_headers`. -/
  use_standard_headers : Bool := Configuration.has_standard_headers
  /-- `Clflags.main_function_name`. -/
  main_function_name : String := "main"
  deriving Repr, Inhabited

namespace Clflags

/-- CompCert's initial flag values (the `ref` initialisers of `Clflags.ml`). -/
def defaultFlags : Clflags := {}

/-! ## `Compopts` extraction bindings (`extraction/extraction.v`) -/

/-- The `CompilerOptions` view of a flag record.  Each field mirrors one
    `Extract Constant Compopts.* => "fun _ -> !Clflags.option_*"` line;
    `va_strict` is `fun _ -> false` (`x86/extractionMachdep.v`). -/
@[reducible] def compilerOptions (f : Clflags) : CompilerOptions where
  optimForSize := f.option_Osize
  propagateFloatConstants := f.option_ffloatconstprop ≥ 1
  generateFloatConstants := f.option_ffloatconstprop ≥ 2
  vaStrict := false
  optimTailcalls := f.option_ftailcalls
  optimConstprop := f.option_fconstprop
  optimCSE := f.option_fcse
  optimRedundancy := f.option_fredundancy
  thumb := f.option_mthumb
  debug := f.option_g

end Clflags

/-- Default compiler options: CompCert's defaults (`-O2`-style pipeline,
    float constant propagation level 2, no debug info). -/
instance instCompilerOptionsDefault : CompilerOptions :=
  Clflags.compilerOptions Clflags.defaultFlags

end LCC
