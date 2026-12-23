/- Faithful embedding of ARM traces and symbol environments into LCC's
   common transition framework. Only event payloads cross the width
   boundary. Execution and memory use their native 32-bit offsets. -/
import LCC.ARM.Termination
import LCC.Common.Behaviors

namespace LCC.ARM

namespace Adapter

def value : Eventval → LCC.Eventval
  | .EVint i => .EVint i
  | .EVlong i => .EVlong i
  | .EVfloat f => .EVfloat f
  | .EVsingle f => .EVsingle f
  | .EVptr_global id d => .EVptr_global id (d.setWidth 64)

def event : Event → LCC.Event
  | .Event_syscall name args res => .Event_syscall name (args.map value) (value res)
  | .Event_vload c id d v => .Event_vload c id (d.setWidth 64) (value v)
  | .Event_vstore c id d v => .Event_vstore c id (d.setWidth 64) (value v)
  | .Event_annot text args => .Event_annot text (args.map value)

def trace (tr : Trace) : LCC.Trace := tr.map event

private def narrowValue : LCC.Eventval → Eventval
  | .EVint i => .EVint i
  | .EVlong i => .EVlong i
  | .EVfloat f => .EVfloat f
  | .EVsingle f => .EVsingle f
  | .EVptr_global id d => .EVptr_global id (d.setWidth 32)

private def narrowEvent : LCC.Event → Event
  | .Event_syscall name args res => .Event_syscall name (args.map narrowValue) (narrowValue res)
  | .Event_vload c id d v => .Event_vload c id (d.setWidth 32) (narrowValue v)
  | .Event_vstore c id d v => .Event_vstore c id (d.setWidth 32) (narrowValue v)
  | .Event_annot text args => .Event_annot text (args.map narrowValue)

private theorem narrow_widen (d : Ptrofs) : (d.setWidth 64).setWidth 32 = d := by
  rw [BitVec.setWidth_setWidth_of_le d (show 32 ≤ 64 by decide),BitVec.setWidth_eq]

private theorem narrow_value (v : Eventval) : narrowValue (value v) = v := by
  cases v <;> simp only [value,narrowValue,narrow_widen]

private theorem narrow_event (e : Event) : narrowEvent (event e) = e := by
  have eq : narrowValue ∘ value = id := funext narrow_value
  cases e <;> simp only [event,narrowEvent,narrow_widen,narrow_value,List.map_map,eq,List.map_id]

theorem trace_injective : Function.Injective trace := by
  intro tr tr' h
  have eq : narrowEvent ∘ event = id := funext narrow_event
  simpa only [trace,List.map_map,eq,List.map_id] using congrArg (List.map narrowEvent) h

/-- Symbols depend on definition order, public names and volatility. Only
    this projection is used, never the common global initializer. -/
def symbolDef {F : Type} (d : Ident × Globdef F Unit) : Ident × LCC.Globdef Unit Unit :=
  (d.1, match d.2 with
   | .Gfun _ => .Gfun ()
   | .Gvar v => .Gvar ⟨(),[],v.gvar_readonly,v.gvar_volatile⟩)

def symbols {F : Type} (p : Program F Unit) : LCC.Senv.T :=
  LCC.Genv.to_senv ((p.prog_defs.map symbolDef).foldl LCC.Genv.add_global
    (LCC.Genv.empty_genv p.prog_public))

private structure Corresponds {F : Type} (full : Genv F) (proj : LCC.Genv.T Unit Unit) : Prop where
  names : proj.genv_symb = full.names
  pub : proj.genv_public = full.pub
  next : proj.genv_next = full.next
  vol : ∀ b, LCC.Genv.block_is_volatile proj b = full.block_is_volatile b

private theorem Corresponds.add {F : Type} {full : Genv F} {proj : LCC.Genv.T Unit Unit}
    (h : Corresponds full proj) (d : Ident × Globdef F Unit) :
    Corresponds (full.add_global d) (LCC.Genv.add_global proj (symbolDef d)) := by
  constructor
  · simp [Genv.add_global,LCC.Genv.add_global,symbolDef,h.names,h.next]
  · exact h.pub
  · exact congrArg Pos.succ h.next
  · intro b
    simp only [Genv.block_is_volatile,LCC.Genv.block_is_volatile,LCC.Genv.find_var_info,
      LCC.Genv.find_def,Genv.add_global,LCC.Genv.add_global,PTree.gsspec,h.next]
    by_cases eq : b = full.next <;> simp only [eq,↓reduceIte]
    · cases d with
      | mk id g => cases g <;> rfl
    · exact h.vol b

private theorem projection {F : Type} (p : Program F Unit) :
    Corresponds (Genv.globalenv p) ((p.prog_defs.map symbolDef).foldl LCC.Genv.add_global
      (LCC.Genv.empty_genv p.prog_public)) := by
  have aux (l : List (Ident × Globdef F Unit)) (g : Genv F) (t : LCC.Genv.T Unit Unit)
      (h : Corresponds g t) : Corresponds (l.foldl Genv.add_global g)
        ((l.map symbolDef).foldl LCC.Genv.add_global t) := by
    induction l generalizing g t with
    | nil => exact h
    | cons d _ ih => exact ih _ _ (h.add d)
  apply aux
  exact ⟨rfl,rfl,rfl,by intro b; simp [LCC.Genv.block_is_volatile,LCC.Genv.find_var_info,
    LCC.Genv.find_def,LCC.Genv.empty_genv,Genv.block_is_volatile,Genv.empty]⟩

theorem symbol_lookup {F : Type} (p : Program F Unit) :
    (symbols p).find_symbol = (Genv.globalenv p).symbols ∧
    (symbols p).block_is_volatile = (Genv.globalenv p).block_is_volatile ∧
    (symbols p).nextblock = (Genv.globalenv p).next := by
  have h := projection p
  exact ⟨funext (fun id => congrArg (PTree.get id) h.names),funext h.vol,h.next⟩

theorem public_lookup {F : Type} (p : Program F Unit) (id : Ident) :
    (symbols p).public_symbol id =
      (((Genv.globalenv p).symbols id).isSome && (Genv.globalenv p).pub.contains id) := by
  have h := projection p
  simp only [symbols,LCC.Genv.to_senv,LCC.Genv.public_symbol,LCC.Genv.find_symbol,
    h.names,h.pub,Genv.symbols]

end Adapter

def Mach.common_step (cfg : Config) (ext : ExternalCall) (ge : Mach.genv)
    (s : Mach.State) (t : LCC.Trace) (s' : Mach.State) : Prop :=
  ∃ tr, Mach.Step cfg ext (Asmgen.return_address_offset cfg) ge s tr s' ∧ Adapter.trace tr = t

def Asm.common_step (cfg : Config) (ext : ExternalCall) (ge : Genv Asm.Fundef)
    (s : Asm.State) (t : LCC.Trace) (s' : Asm.State) : Prop :=
  ∃ tr, Asm.Step cfg ge ext s tr s' ∧ Adapter.trace tr = t

def Mach.semantics (cfg : Config) (ext : ExternalCall) (p : Mach.Program) : Smallstep.Semantics :=
  ⟨Mach.State,Mach.genv,Mach.common_step cfg ext,Mach.InitialState cfg p,Mach.FinalState cfg,
    Genv.globalenv p,Adapter.symbols p⟩

/-- For a machine that decides where a call returns to. -/
def Mach.step_of [Mach.Host] (cfg : Config) (ext : ExternalCall)
    (ra : Mach.Function → Mach.Code → Ptrofs → Prop) (ge : Mach.genv)
    (s : Mach.State) (t : LCC.Trace) (s' : Mach.State) : Prop :=
  ∃ tr, Mach.Step cfg ext ra ge s tr s' ∧ Adapter.trace tr = t

def Mach.semantics_of [Mach.Host] (cfg : Config) (ext : ExternalCall)
    (ra : Mach.Function → Mach.Code → Ptrofs → Prop) (p : Mach.Program) : Smallstep.Semantics :=
  ⟨Mach.State,Mach.genv,Mach.step_of cfg ext ra,Mach.InitialState cfg p,Mach.FinalState cfg,
    Genv.globalenv p,Adapter.symbols p⟩

def Asm.semantics (cfg : Config) (ext : ExternalCall) (p : Asm.Program) : Smallstep.Semantics :=
  ⟨Asm.State,Genv Asm.Fundef,Asm.common_step cfg ext,
    fun s => initial_state cfg p = some s, fun s n => final_state s = some n,
    Genv.globalenv p,Adapter.symbols p⟩

end LCC.ARM
