import LCC.Target.Builtins

open LCC LCC.Target.Builtins

#print axioms LCC.Target.Builtins.PowerBuiltin.sem_inject
#print axioms LCC.Target.Builtins.lookup_sig
#print axioms LCC.Target.Builtins.lookup_built
#print axioms LCC.Target.Builtins.swap_int
#print axioms LCC.Target.Builtins.normalize_pointer
#print axioms LCC.Target.Builtins.eval_built

private def run (t : Target) (name : String) (sg : Signature) (args : List Val) : Option Val :=
  (LCC.Target.Builtins.lookup t name sg).bind fun b => b.eval args

private def standardTest (t : Target) : Bool :=
  let ptr := Vptr .xH 3
  let sig := standard_builtin_sig (.BI_select t.Tptr)
  let other := standard_builtin_sig (.BI_select (if t.ptr64 then .Tint else .Tlong))
  let maxSig := platform_builtin_sig .BI_fmax
  let x86 := match t with | .x86_32 .. | .x86_64 .. => true | _ => false
  let ppc := match t with | .powerpc .. => true | _ => false
  run t "__builtin_sel" sig [Vint 0, Vundef, ptr] == some ptr &&
    run t "__builtin_sel" other [Vint 1, ptr, Vundef] == some Vundef &&
    run t "__builtin_sel" sig [Vint 1, Vptr .xH 0x100000000, Vundef] ==
      some (if t.ptr64 then Vptr .xH 0x100000000 else Vundef) &&
    run t "__builtin_addl" (standard_builtin_sig .BI_addl) [ptr, Vlong 7] ==
      some (if t.ptr64 then Vptr .xH 10 else Vundef) &&
    run t "__builtin_bswap32" (standard_builtin_sig .BI_i32_bswap) [Vint 0x12345678] ==
      some (Vint 0x78563412) &&
    run t "__compcert_i64_udiv" (standard_builtin_sig .BI_i64_udiv) [Vlong 25, Vlong 4] ==
      some (Vlong 6) &&
    (run t "__compcert_i64_udiv" (standard_builtin_sig .BI_i64_udiv) [Vlong 25, Vlong 0]).isNone &&
    (LCC.Target.Builtins.lookup t "__builtin_fmax" maxSig).isSome == x86 &&
    (LCC.Target.Builtins.lookup t "__builtin_isel" PowerBuiltin.isel.sig).isSome == ppc &&
    (LCC.Target.Builtins.lookup t "__builtin_sel" signature_main).isNone

#guard Target.all.all standardTest

private def power := Target.powerpc .ppc32 .linux
#guard PowerBuiltin.table.all fun (name, b) =>
  (LCC.Target.Builtins.lookup power name b.sig).isSome
#guard run power "__builtin_bsel" PowerBuiltin.bsel.sig [Vint 1,Vint 9,Vint 0] == some (Vint 1)
#guard run power "__builtin_isel64" PowerBuiltin.isel64.sig [Vint 0,Vlong 8,Vlong 11] == some (Vlong 11)
#guard run power "__builtin_mulhwu" PowerBuiltin.mulhwu.sig [Vint 0xffffffff,Vint 2] == some (Vint 1)
#guard run power "__builtin_mulhd" PowerBuiltin.mulhd.sig [Vlong 0xffffffffffffffff,Vlong 3] ==
  some (Vlong 0xffffffffffffffff)

private def sqrtNaN (t : Target) :=
  match run t "__builtin_sqrt" (standard_builtin_sig .BI_fsqrt)
      [Vfloat (LCC.Float.of_bits 0xfff8000000000012)] with
  | some (Vfloat f) => some (LCC.Float.to_bits f)
  | _ => none

#guard sqrtNaN .rv64 == some 0x7ff8000000000000
#guard sqrtNaN power == some 0xfff8000000000012
