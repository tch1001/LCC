/-
  The signature of EF_malloc depends on the target's size_t. Other
  external declarations either include a signature or use fixed Xtypes.
-/
import LCC.Target.Layout
import LCC.Backend.Cminor
import LCC.Cfrontend.Csharpminor

namespace LCC.Target

def efSig (t : Target) : ExternalFunction → Signature
  | .EF_malloc => ⟨[t.Xsize_t], .Xptr, cc_default⟩
  | ef => LCC.ef_sig ef

theorem efSig_built (ef : ExternalFunction) : built.efSig ef = LCC.ef_sig ef := by
  cases ef <;> rfl

theorem malloc_sig (t : Target) :
    t.proj_sig_args (t.efSig .EF_malloc) = [t.Tptr] ∧
    t.proj_sig_res (t.efSig .EF_malloc) = t.Tptr := by
  cases t <;> exact ⟨rfl, rfl⟩

def cminorSig (t : Target) : LCC.Cminor.fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => t.efSig ef

def csharpminorSig (t : Target) : LCC.Csharpminor.fundef → Signature
  | .Internal f => f.fn_sig
  | .External ef => t.efSig ef

theorem cminorSig_built (fd : LCC.Cminor.fundef) : built.cminorSig fd = LCC.Cminor.funsig fd := by
  cases fd <;> first | rfl | exact efSig_built _

theorem csharpminorSig_built (fd : LCC.Csharpminor.fundef) :
    built.csharpminorSig fd = LCC.Csharpminor.funsig fd := by
  cases fd <;> first | rfl | exact efSig_built _

/-- Conventions1.v requires explicit normalization of small results for
    x86 and of small arguments and results for AAPCS64. -/
def normalizeResult (t : Target) (ty : Xtype) : Bool :=
  match t, ty with
  | .aarch64 .linux, .Xbool => true
  | .aarch64 .linux, .Xint8signed | .aarch64 .linux, .Xint8unsigned
  | .aarch64 .linux, .Xint16signed | .aarch64 .linux, .Xint16unsigned => true
  | .x86_32 _, .Xint8signed | .x86_32 _, .Xint8unsigned
  | .x86_32 _, .Xint16signed | .x86_32 _, .Xint16unsigned
  | .x86_64 _, .Xint8signed | .x86_64 _, .Xint8unsigned
  | .x86_64 _, .Xint16signed | .x86_64 _, .Xint16unsigned => true
  | _, _ => false

def normalizeParameter (t : Target) (ty : Xtype) : Bool :=
  match t with
  | .aarch64 .linux => t.normalizeResult ty
  | _ => false

end LCC.Target
