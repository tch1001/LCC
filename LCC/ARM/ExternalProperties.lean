/- Trace matching of common/Events.v for the 32-bit symbol environment, and
   the requirements the ARM proofs place on external calls. The relation on
   embedded traces is the one used for receptiveness and determinacy. -/
import LCC.ARM.Smallstep
import LCC.ARM.Lineartyping
import LCC.ARM.Separation
import LCC.ARM.ExternalProof

namespace LCC.ARM

def eventval_type : Eventval → Typ
  | .EVint _ => .Tint
  | .EVlong _ => .Tlong
  | .EVfloat _ => .Tfloat
  | .EVsingle _ => .Tsingle
  | .EVptr_global _ _ => .Tint

def Senv.public_symbol (se : Senv) (id : Ident) : Bool := (se.symbols id).isSome && se.pub.contains id

def eventval_valid (se : Senv) : Eventval → Prop
  | .EVptr_global id _ => se.public_symbol id = true
  | _ => True

/-- `Events.match_traces`: results supplied by the outside world may vary
    while remaining valid and of the same type. -/
inductive MatchTraces (se : Senv) : Trace → Trace → Prop where
  | silent : MatchTraces se [] []
  | syscall (name : String) (args : List Eventval) (r₁ r₂ : Eventval)
      (h₁ : eventval_valid se r₁) (h₂ : eventval_valid se r₂)
      (ht : eventval_type r₁ = eventval_type r₂) :
      MatchTraces se [.Event_syscall name args r₁] [.Event_syscall name args r₂]
  | vload (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (r₁ r₂ : Eventval)
      (h₁ : eventval_valid se r₁) (h₂ : eventval_valid se r₂)
      (ht : eventval_type r₁ = eventval_type r₂) :
      MatchTraces se [.Event_vload chunk id ofs r₁] [.Event_vload chunk id ofs r₂]
  | vstore (chunk : MemoryChunk) (id : Ident) (ofs : Ptrofs) (arg : Eventval) :
      MatchTraces se [.Event_vstore chunk id ofs arg] [.Event_vstore chunk id ofs arg]
  | annot (text : String) (args : List Eventval) :
      MatchTraces se [.Event_annot text args] [.Event_annot text args]

namespace Adapter

/-- `MatchTraces` on the embedded traces of the common framework. -/
def Match (se : Senv) (t₁ t₂ : LCC.Trace) : Prop :=
  ∃ a b, trace a = t₁ ∧ trace b = t₂ ∧ MatchTraces se a b

theorem Match.elim {se : Senv} {a : Trace} {t : LCC.Trace} (h : Match se (trace a) t) :
    ∃ b, trace b = t ∧ MatchTraces se a b := by
  obtain ⟨a',b,ea,eb,hm⟩ := h
  cases trace_injective ea
  exact ⟨b,eb,hm⟩

theorem trace_nil {a : Trace} (h : trace a = E0) : a = [] := List.map_eq_nil_iff.mp h

theorem Match.silent_right {se : Senv} {t : LCC.Trace} (h : Match se E0 t) : t = E0 := by
  obtain ⟨a,b,ea,eb,hm⟩ := h
  cases trace_nil ea
  cases hm
  exact eb.symm

theorem Match.silent_left {se : Senv} {t : LCC.Trace} (h : Match se t E0) : t = E0 := by
  obtain ⟨a,b,ea,eb,hm⟩ := h
  cases trace_nil eb
  cases hm
  exact ea.symm

end Adapter

/-- The requirements of `Events.extcall_properties` used by the ARM backend
    from Linear to assembly. -/
structure ExternalOk (ext : ExternalCall) : Prop where
  typed : ExternalTyped ext
  injects : Separation.ExternalInjects ext
  compatible : Asmgen.ExternalCompatible ext
  receptive : ∀ {ef se args m t t' v m'}, ext ef se args m t v m' → MatchTraces se t t' →
    ∃ v' m'', ext ef se args m t' v' m''
  determinate : ∀ {ef se args m t₁ v₁ m₁ t₂ v₂ m₂}, ext ef se args m t₁ v₁ m₁ →
    ext ef se args m t₂ v₂ m₂ → MatchTraces se t₁ t₂ ∧ (t₁ = t₂ → v₁ = v₂ ∧ m₁ = m₂)
  single : ∀ {ef se args m t v m'}, ext ef se args m t v m' → t.length ≤ 1

end LCC.ARM
