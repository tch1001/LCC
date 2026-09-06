/-
  LCC — Lean C Compiler
  Port of `cparser/Machine.ml` — machine-dependent aspects of the C
  front-end (sizes, alignments, struct passing conventions).  UNVERIFIED
  GLUE (CompCert has it in OCaml too).

  Deviations from the OCaml original:
  - OCaml keeps the current configuration in a global `config : t ref`
    that "must be initialized before use".  There is no global state in
    Lean: `Machine.config` is a plain constant, fixed to the x86-64 ELF
    configuration `x86_64` (the only target LCC supports).  `Cutil` and its
    clients read `Machine.config` directly.  `undef` is kept for
    completeness.
  - OCaml `int` sizes/alignments are Lean `Nat`.
-/
import LCC.Cparser.C

namespace LCC.Cparser.Machine

/-- OCaml `Machine.struct_passing_style`. -/
inductive struct_passing_style : Type where
  | SP_ref_callee    -- by reference, callee takes copy
  | SP_ref_caller    -- by reference, caller takes copy
  | SP_split_args    -- by value, as a sequence of ints
deriving Repr, DecidableEq, Inhabited

/-- OCaml `Machine.struct_return_style`. -/
inductive struct_return_style : Type where
  | SR_int1248   -- return by content if size is 1, 2, 4 or 8 bytes
  | SR_int1to4   -- return by content if size is <= 4
  | SR_int1to8   -- return by content if size is <= 8
  | SR_ref       -- always return by assignment to a reference given as extra argument
deriving Repr, DecidableEq, Inhabited

/-- OCaml `Machine.t`: a machine configuration. -/
structure t : Type where
  name : String
  char_signed : Bool
  sizeof_ptr : Nat
  sizeof_short : Nat
  sizeof_int : Nat
  sizeof_long : Nat
  sizeof_longlong : Nat
  sizeof_float : Nat
  sizeof_double : Nat
  sizeof_longdouble : Nat
  sizeof_void : Option Nat
  sizeof_fun : Option Nat
  wchar_ikind : LCC.C.ikind
  sizeof_size_t : Nat
  sizeof_ptrdiff_t : Nat
  sizeof_intreg : Nat
  alignof_ptr : Nat
  alignof_short : Nat
  alignof_int : Nat
  alignof_long : Nat
  alignof_longlong : Nat
  alignof_float : Nat
  alignof_double : Nat
  alignof_longdouble : Nat
  alignof_void : Option Nat
  alignof_fun : Option Nat
  bigendian : Bool
  bitfields_msb_first : Bool
  supports_unaligned_accesses : Bool
  struct_passing_style : struct_passing_style
  struct_return_style : struct_return_style
deriving Repr, DecidableEq

/-- OCaml `Machine.ilp32ll64`. -/
def ilp32ll64 : t := {
  name := "ilp32ll64"
  char_signed := false
  sizeof_ptr := 4
  sizeof_short := 2
  sizeof_int := 4
  sizeof_long := 4
  sizeof_longlong := 8
  sizeof_float := 4
  sizeof_double := 8
  sizeof_longdouble := 8
  sizeof_void := none
  sizeof_fun := none
  wchar_ikind := .IInt
  sizeof_size_t := 4
  sizeof_ptrdiff_t := 4
  sizeof_intreg := 4
  alignof_ptr := 4
  alignof_short := 2
  alignof_int := 4
  alignof_long := 4
  alignof_longlong := 8
  alignof_float := 4
  alignof_double := 8
  alignof_longdouble := 8
  alignof_void := none
  alignof_fun := none
  bigendian := false
  bitfields_msb_first := false
  supports_unaligned_accesses := false
  struct_passing_style := .SP_ref_callee
  struct_return_style := .SR_ref
}

/-- OCaml `Machine.i32lpll64`. -/
def i32lpll64 : t := {
  name := "i32lpll64"
  char_signed := false
  sizeof_ptr := 8
  sizeof_short := 2
  sizeof_int := 4
  sizeof_long := 8
  sizeof_longlong := 8
  sizeof_float := 4
  sizeof_double := 8
  sizeof_longdouble := 8
  sizeof_void := none
  sizeof_fun := none
  wchar_ikind := .IInt
  sizeof_size_t := 8
  sizeof_ptrdiff_t := 8
  sizeof_intreg := 8
  alignof_ptr := 8
  alignof_short := 2
  alignof_int := 4
  alignof_long := 8
  alignof_longlong := 8
  alignof_float := 4
  alignof_double := 8
  alignof_longdouble := 8
  alignof_void := none
  alignof_fun := none
  bigendian := false
  bitfields_msb_first := false
  supports_unaligned_accesses := false
  struct_passing_style := .SP_ref_callee
  struct_return_style := .SR_ref
}

/-- OCaml `Machine.il32pll64`. -/
def il32pll64 : t := {
  name := "il32pll64"
  char_signed := false
  sizeof_ptr := 8
  sizeof_short := 2
  sizeof_int := 4
  sizeof_long := 4
  sizeof_longlong := 8
  sizeof_float := 4
  sizeof_double := 8
  sizeof_longdouble := 8
  sizeof_void := none
  sizeof_fun := none
  wchar_ikind := .IInt
  sizeof_size_t := 8
  sizeof_ptrdiff_t := 8
  sizeof_intreg := 8
  alignof_ptr := 8
  alignof_short := 2
  alignof_int := 4
  alignof_long := 4
  alignof_longlong := 8
  alignof_float := 4
  alignof_double := 8
  alignof_longdouble := 8
  alignof_void := none
  alignof_fun := none
  bigendian := false
  bitfields_msb_first := false
  supports_unaligned_accesses := false
  struct_passing_style := .SP_ref_callee
  struct_return_style := .SR_ref
}

/-! ## Canned configurations for some ABIs -/

/-- OCaml `Machine.x86_32`. -/
def x86_32 : t :=
  { ilp32ll64 with name := "x86_32", char_signed := true,
                   alignof_longlong := 4, alignof_double := 4,
                   alignof_longdouble := 4,
                   supports_unaligned_accesses := true,
                   struct_passing_style := .SP_split_args,
                   struct_return_style := .SR_ref }

/-- OCaml `Machine.x86_32_macos`. -/
def x86_32_macos : t :=
  { x86_32 with struct_passing_style := .SP_split_args,
                struct_return_style := .SR_int1248 }

/-- OCaml `Machine.x86_32_bsd`. -/
def x86_32_bsd : t := x86_32_macos

/-- OCaml `Machine.x86_64` (the LCC target: x86-64 ELF). -/
def x86_64 : t :=
  { i32lpll64 with name := "x86_64", char_signed := true,
                   struct_passing_style := .SP_ref_callee,  -- (OCaml comment: wrong)
                   struct_return_style := .SR_ref }          -- (OCaml comment: to check)

/-- OCaml `Machine.win32`. -/
def win32 : t :=
  { ilp32ll64 with name := "win32", char_signed := true,
                   wchar_ikind := .IUShort,
                   struct_passing_style := .SP_split_args,
                   struct_return_style := .SR_ref }

/-- OCaml `Machine.win64`. -/
def win64 : t :=
  { il32pll64 with name := "win64", char_signed := true,
                   wchar_ikind := .IUShort }

/-- OCaml `Machine.ppc_32_bigendian`. -/
def ppc_32_bigendian : t :=
  { ilp32ll64 with name := "powerpc",
                   bigendian := true,
                   wchar_ikind := .ILong,
                   bitfields_msb_first := true,
                   supports_unaligned_accesses := true,
                   struct_passing_style := .SP_ref_caller,
                   struct_return_style := .SR_int1to8 }

/-- OCaml `Machine.ppc_32_r64_bigendian`. -/
def ppc_32_r64_bigendian : t := { ppc_32_bigendian with sizeof_intreg := 8 }

/-- OCaml `Machine.ppc_32_diab_bigendian`. -/
def ppc_32_diab_bigendian : t := { ppc_32_bigendian with wchar_ikind := .IUShort }

/-- OCaml `Machine.ppc_32_r64_diab_bigendian`. -/
def ppc_32_r64_diab_bigendian : t := { ppc_32_diab_bigendian with sizeof_intreg := 8 }

/-- OCaml `Machine.ppc_32_linux_bigendian`. -/
def ppc_32_linux_bigendian : t := { ppc_32_bigendian with struct_return_style := .SR_ref }

/-- OCaml `Machine.ppc_32_r64_linux_bigendian`. -/
def ppc_32_r64_linux_bigendian : t := { ppc_32_linux_bigendian with sizeof_intreg := 8 }

/-- OCaml `Machine.arm_littleendian`. -/
def arm_littleendian : t :=
  { ilp32ll64 with name := "arm",
                   wchar_ikind := .IUInt,
                   struct_passing_style := .SP_split_args,
                   struct_return_style := .SR_int1to4 }

/-- OCaml `Machine.arm_bigendian`. -/
def arm_bigendian : t :=
  { arm_littleendian with bigendian := true, bitfields_msb_first := true }

/-- OCaml `Machine.rv32`. -/
def rv32 : t :=
  { ilp32ll64 with name := "rv32",
                   struct_passing_style := .SP_ref_callee,
                   struct_return_style := .SR_ref }

/-- OCaml `Machine.rv64`. -/
def rv64 : t :=
  { i32lpll64 with name := "rv64",
                   struct_passing_style := .SP_ref_callee,
                   struct_return_style := .SR_ref }

/-- OCaml `Machine.aarch64`. -/
def aarch64 : t :=
  { i32lpll64 with name := "aarch64",
                   wchar_ikind := .IUInt,
                   struct_passing_style := .SP_ref_callee,
                   struct_return_style := .SR_ref }

/-- OCaml `Machine.aarch64_apple`. -/
def aarch64_apple : t :=
  { aarch64 with char_signed := true, wchar_ikind := .IInt }

/-- OCaml `Machine.gcc_extensions`: add GCC extensions re: sizeof and
    alignof of `void` and functions. -/
def gcc_extensions (c : t) : t :=
  { c with sizeof_void := some 1, sizeof_fun := some 1,
           alignof_void := some 1, alignof_fun := some 1 }

/-- OCaml `Machine.compcert_interpreter`: normalize configuration for use
    with the CompCert reference interpreter. -/
def compcert_interpreter (c : t) : t :=
  { c with supports_unaligned_accesses := false }

/-- OCaml `Machine.undef`: the undefined configuration. -/
def undef : t := {
  name := "UNDEFINED"
  char_signed := false
  sizeof_ptr := 0
  sizeof_short := 0
  sizeof_int := 0
  sizeof_long := 0
  sizeof_longlong := 0
  sizeof_float := 0
  sizeof_double := 0
  sizeof_longdouble := 0
  sizeof_void := none
  sizeof_fun := none
  wchar_ikind := .IInt
  sizeof_size_t := 0
  sizeof_ptrdiff_t := 0
  sizeof_intreg := 0
  alignof_ptr := 0
  alignof_short := 0
  alignof_int := 0
  alignof_long := 0
  alignof_longlong := 0
  alignof_float := 0
  alignof_double := 0
  alignof_longdouble := 0
  alignof_void := none
  alignof_fun := none
  bigendian := false
  bitfields_msb_first := false
  supports_unaligned_accesses := false
  struct_passing_style := .SP_ref_callee
  struct_return_style := .SR_ref
}

instance : Inhabited t := ⟨undef⟩

/-- OCaml `Machine.config : t ref` — the current configuration.  In LCC it
    is the fixed x86-64 ELF configuration, exactly what CompCert's driver
    (`Frontend.init`) installs for `x86_64-linux`:
    `Machine.config := Machine.x86_64`.  (`gcc_extensions` is not applied
    by the driver; the reference interpreter's `compcert_interpreter`
    normalization is a no-op on `x86_64`.) -/
def config : t := x86_64

end LCC.Cparser.Machine
