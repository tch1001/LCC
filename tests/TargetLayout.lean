import LCC.Target.Layout
import LCC.Target.Machine

open LCC LCC.Ctypes

#print axioms LCC.Target.machine_layout
#print axioms LCC.Target.built_cutil
#print axioms LCC.Target.access_size
#print axioms LCC.Target.Layout.offset_in_range
#print axioms LCC.Target.Layout.offset_no_overlap
#print axioms LCC.Target.Layout.unionOffset_in_range
#print axioms LCC.Target.measure_built

private def byteTy : type := .Tint .I8 .Unsigned noattr
private def pointer : type := .Tpointer byteTy noattr
private def longTy : type := .Tlong .Unsigned noattr
private def tag : Ident := .xH
private def outer : Ident := .xO .xH
private def fields : members :=
  [.Member_plain .xH byteTy, .Member_plain (.xO .xH) pointer,
   .Member_plain (.xI .xH) longTy, .Member_plain (.xO (.xO .xH)) pointer]
private def nested : members := [.Member_plain .xH (.Tarray (.Tstruct tag noattr) 3 noattr)]
private def defs : List composite_definition :=
  [.Composite tag .Struct fields noattr, .Composite outer .Union nested noattr]

private def test (t : Target) (structSize alignment offset : Int) : Bool :=
  match t.layout defs with
  | .error _ => false
  | .ok l =>
    l.size (.Tstruct tag noattr) == structSize &&
    l.alignment (.Tstruct tag noattr) == alignment &&
    l.size (.Tunion outer noattr) == 3 * structSize &&
    l.alignment (.Tunion outer noattr) == alignment &&
    l.alignment (.Tfloat .F64 noattr) == t.align_float64 &&
    l.alignment (.Tfloat .F64 { noattr with attr_alignas := some 4 }) == 16 &&
    l.alignment (.Tfloat .F64 { noattr with attr_alignas := some 1 }) == 2 &&
    (match l.offset (.xO .xH) fields with | .ok (n, .Full) => n == offset | _ => false) &&
    (match l.unionOffset .xH nested with | .ok (0, .Full) => true | _ => false)

#guard Target.all.all fun t =>
  if t.ptr64 then test t 32 8 8
  else if t.align_int64 == 4 then test t 20 4 4
  else test t 24 8 4

#guard (Target.arm .armv7a true .eabi).abi_macros == ["-D__COMPCERT_WCHAR_TYPE__=unsigned int"]
#guard (Target.powerpc .ppc64 .diab).abi_macros == ["-D__COMPCERT_WCHAR_TYPE__=unsigned short"]
#guard (Target.aarch64 .macos).is_signed_ikind .IChar
#guard !(Target.aarch64 .linux).is_signed_ikind .IChar
#guard Target.rv32.proj_sig_args ⟨[.Xptr,.Xlong,.Xint], .Xptr, cc_default⟩ == [.Tint,.Tlong,.Tint]
#guard Target.rv64.proj_sig_args ⟨[.Xptr,.Xlong,.Xint], .Xptr, cc_default⟩ == [.Tlong,.Tlong,.Tint]
#guard Target.rv32.access_mode pointer == .By_value .Mint32
#guard Target.rv64.access_mode pointer == .By_value .Mint64
#guard match Target.rv32.layout (defs ++ defs) with | .error _ => true | _ => false
#guard match Target.rv64.layout defs.reverse with | .error _ => true | _ => false
