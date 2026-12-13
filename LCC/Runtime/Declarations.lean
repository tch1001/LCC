/-
  Bridge from the C2C helper declarations to the exact names/signatures
  used for runtime validation, including the remaining external interface.
-/
import LCC.Cfrontend.C2C
import LCC.Runtime.Call
import LCC.Runtime.VarargBytes

namespace LCC.Runtime.X86

open Cfrontend.C2C Cparser.Diagnostics

namespace Vararg

def Kind.name : Kind → String
  | .int32 => "__compcert_va_int32"
  | .int64 => "__compcert_va_int64"
  | .float64 => "__compcert_va_float64"
  | .composite => "__compcert_va_composite"

def Kind.sig : Kind → Signature
  | .int32 => ⟨[.Xptr],.Xint,cc_default⟩
  | .int64 => ⟨[.Xptr],.Xlong,cc_default⟩
  | .float64 => ⟨[.Xptr],.Xfloat,cc_default⟩
  | .composite => ⟨[.Xptr,.Xlong],.Xptr,cc_default⟩

def Kind.ef (k : Kind) : ExternalFunction := .EF_runtime k.name k.sig

theorem no_builtin (k : Kind) : lookup_builtin_function k.name k.sig = none := by
  cases k <;> decide +kernel

/-- Unlike the conversions, these names go through the parameterized
    external semantics in Events. No behavior for that parameter is assumed. -/
theorem dispatch [calls : ExternalCalls] (k : Kind) :
    external_call k.ef = calls.external_functions_sem k.name k.sig := by
  change builtin_or_external_sem k.name k.sig = _
  rw [builtin_or_external_sem,no_builtin]

end Vararg

abbrev Entry := String × Ctypes.type × List Ctypes.type

def runtimeDecl (e : Entry) : ExternalFunction :=
  .EF_runtime e.1 (Ctypes.signature_of_type e.2.2 e.2.1 cc_default)

theorem conversions_declared (k : Conversion) :
    k.ef ∈ helper_functions.map runtimeDecl := by
  cases k <;> decide +kernel

theorem va_declared (k : Vararg.Kind) : k.ef ∈ helper_functions.map runtimeDecl := by
  cases k <;> decide +kernel

/-- Membership as an actual external Csyntax declaration. -/
def Declared (defs : List (Ident × globdef)) (ef : ExternalFunction) : Prop :=
  ∃ id args res, (id, Globdef.Gfun (.External ef args res cc_default)) ∈ defs

private theorem bind_ok {α β : Type} {x : C2CM α} {s s' : Cfrontend.C2C.State} {d : DiagState}
    {a : α} (h : (x.run s).run d = .ok ((a,s'),d)) (f : α → C2CM β) :
    ((x >>= f).run s).run d = ((f a).run s').run d := by
  unfold Diag.run at *
  rw [StateT.run_bind, StateT.run_bind,h]
  rfl

private theorem map_declarations (xs : List Entry) (s : Cfrontend.C2C.State) (d : DiagState) :
    ∃ defs s', ((xs.mapM helper_function_declaration).run s).run d = .ok ((defs,s'),d) ∧
      ∀ ef ∈ xs.map runtimeDecl, Declared defs ef := by
  induction xs generalizing s with
  | nil => exact ⟨[],s,rfl,by simp⟩
  | cons e xs ih =>
    obtain ⟨name,res,args⟩ := e
    let entry : Entry := (name,res,args)
    let id := (Atoms.intern_string s.atoms name).1
    let s₁ : Cfrontend.C2C.State := {s with atoms := (Atoms.intern_string s.atoms name).2}
    let g : Ident × globdef := (id,.Gfun (.External (runtimeDecl entry) args res cc_default))
    have head : ((helper_function_declaration entry).run s).run d = .ok ((g,s₁),d) := rfl
    obtain ⟨defs,s',hr,hmem⟩ := ih s₁
    refine ⟨g::defs,s',?_,?_⟩
    · change (((entry::xs).mapM helper_function_declaration).run s).run d = _
      rw [List.mapM_cons, bind_ok head, bind_ok hr]
      rfl
    · intro ef h
      rcases List.mem_cons.mp h with rfl | ht
      · exact ⟨id,args,res,.head _⟩
      · obtain ⟨i,as,ty,hin⟩ := hmem ef ht
        exact ⟨i,as,ty,.tail _ hin⟩

/-- Running C2C.add_helper_functions really emits all seven declarations
    in one translation with the same diagnostics state and arbitrary globals.
    The eighth (saveregs) is injected later by the expander. -/
theorem add_helpers (globs : List (Ident × globdef)) (s : Cfrontend.C2C.State) (d : DiagState) :
    ∃ defs s', ((add_helper_functions globs).run s).run d = .ok ((defs,s'),d) ∧
      (∀ k : Conversion, Declared defs k.ef) ∧ (∀ k : Vararg.Kind, Declared defs k.ef) := by
  obtain ⟨defs,s',h,hmem⟩ := map_declarations helper_functions s d
  have extend (ef : ExternalFunction) (hin : ef ∈ helper_functions.map runtimeDecl) :
      Declared (defs ++ globs) ef := by
    obtain ⟨i,as,res,hm⟩ := hmem ef hin
    exact ⟨i,as,res,List.mem_append_left _ hm⟩
  refine ⟨defs ++ globs,s',?_,fun k => extend _ (conversions_declared k),
    fun k => extend _ (va_declared k)⟩
  rw [add_helper_functions, bind_ok h]
  rfl

end LCC.Runtime.X86
