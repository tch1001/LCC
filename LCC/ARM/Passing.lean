/- What the physical calling convention does to values in registers.

   The register allocator sees registers that hold any value. At a call that
   uses other registers than the allocator assigned, copies move singles and
   doubles there and back. A value of the wrong type does not survive, nor
   does a register that a copy overwrites. The semantics of Linear and Mach
   take this effect as a parameter. By default there is none. -/
import LCC.ARM.Locations

namespace LCC.ARM

/-- `any`: every value. `single` and `double`: values of that type. -/
inductive Kind where
  | any | single | double | lost
  deriving DecidableEq, Repr, Inhabited

namespace Kind

def filter : Kind → Val → Val
  | .any, v => v
  | .single, .Vsingle s => .Vsingle s
  | .double, .Vfloat d => .Vfloat d
  | _, _ => .Vundef

@[simp] theorem filter_any (v : Val) : any.filter v = v := rfl
@[simp] theorem filter_lost (v : Val) : lost.filter v = .Vundef := by cases v <;> rfl
@[simp] theorem filter_undef (k : Kind) : k.filter .Vundef = .Vundef := by cases k <;> rfl

theorem filter_or (k : Kind) (v : Val) : k.filter v = .Vundef ∨ k.filter v = v := by
  cases k <;> cases v <;> first | exact .inl rfl | exact .inr rfl

@[simp] theorem filter_filter (k : Kind) (v : Val) : k.filter (k.filter v) = k.filter v := by
  cases k <;> cases v <;> rfl

theorem filter_type (k : Kind) {v : Val} {t : Typ} (h : v.has_type t) : (k.filter v).has_type t := by
  rcases k.filter_or v with e|e <;> rw [e]
  · trivial
  · exact h

end Kind

structure Passage where
  args : Signature → Mreg → Kind
  results : Signature → Mreg → Kind
  args_saved : ∀ sg r, is_callee_save r = true → args sg r = .any
  results_saved : ∀ sg r, is_callee_save r = true → results sg r = .any

/-- The effect of calls on registers. -/
class Passing where
  passage : Option Passage

instance (priority := low) Passing.direct : Passing := ⟨none⟩

namespace Passing

def regs (k : Mreg → Kind) (rs : Mreg → Val) : Mreg → Val := fun r => (k r).filter (rs r)

def locs (k : Mreg → Kind) (ls : Locmap.t) : Locmap.t
  | .R r => (k r).filter (ls (.R r))
  | l => ls l

variable [P : Passing]

def argRegs (sg : Signature) (rs : Mreg → Val) : Mreg → Val :=
  match passage with
  | none => rs
  | some p => regs (p.args sg) rs

def resultRegs (sg : Signature) (rs : Mreg → Val) : Mreg → Val :=
  match passage with
  | none => rs
  | some p => regs (p.results sg) rs

def argLocs (sg : Signature) (ls : Locmap.t) : Locmap.t :=
  match passage with
  | none => ls
  | some p => locs (p.args sg) ls

def resultLocs (sg : Signature) (ls : Locmap.t) : Locmap.t :=
  match passage with
  | none => ls
  | some p => locs (p.results sg) ls

variable {sg : Signature} {ls : Locmap.t} {rs : Mreg → Val} {r : Mreg}

omit P in @[simp] theorem direct_argRegs : @argRegs .direct sg rs = rs := rfl
omit P in @[simp] theorem direct_resultRegs : @resultRegs .direct sg rs = rs := rfl
omit P in @[simp] theorem direct_argLocs : @argLocs .direct sg ls = ls := rfl
omit P in @[simp] theorem direct_resultLocs : @resultLocs .direct sg ls = ls := rfl

omit P in
/-- A location keeps its value or loses it. -/
theorem locs_or (k : Mreg → Kind) (ls : Locmap.t) (l : Loc) : locs k ls l = .Vundef ∨ locs k ls l = ls l := by
  cases l with
  | R r => exact (k r).filter_or _
  | S => exact .inr rfl

theorem argLocs_or (l : Loc) : argLocs sg ls l = .Vundef ∨ argLocs sg ls l = ls l := by
  obtain ⟨_|p⟩ := P
  · exact .inr rfl
  · exact locs_or _ _ _

theorem resultLocs_or (l : Loc) : resultLocs sg ls l = .Vundef ∨ resultLocs sg ls l = ls l := by
  obtain ⟨_|p⟩ := P
  · exact .inr rfl
  · exact locs_or _ _ _

@[simp] theorem argLocs_slot (sl : Slot) (ofs : Int) (ty : Typ) :
    argLocs sg ls (.S sl ofs ty) = ls (.S sl ofs ty) := by
  obtain ⟨_|p⟩ := P <;> rfl

@[simp] theorem resultLocs_slot (sl : Slot) (ofs : Int) (ty : Typ) :
    resultLocs sg ls (.S sl ofs ty) = ls (.S sl ofs ty) := by
  obtain ⟨_|p⟩ := P <;> rfl

theorem argLocs_saved (h : is_callee_save r = true) : argLocs sg ls (.R r) = ls (.R r) := by
  obtain ⟨_|p⟩ := P
  · rfl
  · simp [argLocs,passage,locs,p.args_saved sg r h]

theorem resultLocs_saved (h : is_callee_save r = true) : resultLocs sg ls (.R r) = ls (.R r) := by
  obtain ⟨_|p⟩ := P
  · rfl
  · simp [resultLocs,passage,locs,p.results_saved sg r h]

/-- The same filter on both sides. -/
theorem args_related {R : Val → Val → Prop} (undef : ∀ v, R .Vundef v)
    (keep : ∀ (k : Kind) v w, R v w → k.filter v = v → k.filter v ≠ .Vundef → R (k.filter v) (k.filter w))
    (h : R (ls (.R r)) (rs r)) : R (argLocs sg ls (.R r)) (argRegs sg rs r) := by
  obtain ⟨_|p⟩ := P
  · exact h
  · change R ((p.args sg r).filter (ls (.R r))) ((p.args sg r).filter (rs r))
    by_cases u : (p.args sg r).filter (ls (.R r)) = .Vundef
    · rw [u]; exact undef _
    · exact keep _ _ _ h (((p.args sg r).filter_or _).resolve_left u) u

theorem results_related {R : Val → Val → Prop} (undef : ∀ v, R .Vundef v)
    (keep : ∀ (k : Kind) v w, R v w → k.filter v = v → k.filter v ≠ .Vundef → R (k.filter v) (k.filter w))
    (h : R (ls (.R r)) (rs r)) : R (resultLocs sg ls (.R r)) (resultRegs sg rs r) := by
  obtain ⟨_|p⟩ := P
  · exact h
  · change R ((p.results sg r).filter (ls (.R r))) ((p.results sg r).filter (rs r))
    by_cases u : (p.results sg r).filter (ls (.R r)) = .Vundef
    · rw [u]; exact undef _
    · exact keep _ _ _ h (((p.results sg r).filter_or _).resolve_left u) u

end Passing
end LCC.ARM
