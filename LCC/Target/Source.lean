/-
  Machine-dependent source constructors. In particular, the ordinary
  Csyntax.Eselection embeds the deployed builtin signature in its AST.
  Construct it with the selected pointer width before lowering.
-/
import LCC.Target.CminorBuiltins
import LCC.Target.Machine
import LCC.Cfrontend.Csyntax

namespace LCC.Target.Source

open Ctypes Csyntax

def sizeType (t : Target) : type :=
  if t.ptr64 then .Tlong .Unsigned noattr else .Tint .I32 .Unsigned noattr

def differenceType (t : Target) : type :=
  if t.ptr64 then .Tlong .Signed noattr else type_int32s

theorem integer_layout (t : Target) (l : Layout t) :
    argtype_of_type (sizeType t) = t.Xsize_t ∧ t.typ_of_type (sizeType t) = t.Tptr ∧
    t.typ_of_type (differenceType t) = t.Tptr ∧
    l.size (sizeType t) = t.machine.sizeof_size_t ∧
    l.size (differenceType t) = t.machine.sizeof_ptrdiff_t := by
  obtain ⟨_, _, hs, hd, _⟩ := machine_layout t
  rw [hs, hd]
  cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def selectSignature (t : Target) (ty : type) : Signature :=
  standard_builtin_sig (.BI_select (t.typ_of_type ty))

def selection (t : Target) (cond yes no : expr) (ty : type) : expr :=
  .Ebuiltin (.EF_builtin "__builtin_sel" (selectSignature t ty))
    [type_bool, ty, ty] (.Econs cond (.Econs yes (.Econs no .Enil))) ty

theorem selection_built (cond yes no : expr) (ty : type) :
    selection built cond yes no ty = Eselection cond yes no ty := by
  unfold selection selectSignature
  rw [built_access.2]
  rfl

theorem select_pointer_signature (t : Target) (ty : type) (a : attr) :
    selectSignature t (.Tpointer ty a) =
      ⟨[.Xint, t.Xsize_t, t.Xsize_t], t.Xsize_t, cc_default⟩ := by
  cases t <;> rfl

theorem select_pointer_lookup (t : Target) (ty : type) (a : attr) :
    Builtins.lookup t "__builtin_sel" (selectSignature t (.Tpointer ty a)) =
      some (.standard (.BI_select t.Tptr)) := by
  cases t <;> rfl

theorem select_pointer_eval (t : Target) (ty : type) (a : attr)
    (b c : Block) (x y : t.Ptrofs) (n : Int32) (m : Mem) :
    Cminor.runKnown t "__builtin_sel" (selectSignature t (.Tpointer ty a))
      [.Vint n, .Vptr b (x.setWidth 64), .Vptr c (y.setWidth 64)] m =
        some (E0, if I32.eq n I32.zero then .Vptr c (y.setWidth 64) else .Vptr b (x.setWidth 64), m) := by
  simp only [Cminor.runKnown, select_pointer_lookup, Builtins.Known.eval, Builtins.standard,
    Option.bind_eq_bind, Option.bind_some]
  split <;> rw [Builtins.normalize_pointer] <;> rfl

end LCC.Target.Source
