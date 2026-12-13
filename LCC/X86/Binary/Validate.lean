/- Closed-function profile for translation validation of system-assembled
   and linked x86-64 artifacts. The ordinary driver stays unchanged. -/
import LCC.X86.Binary.Code

namespace LCC.Binary
open Elf

abbrev Apart (o n p m : Nat) : Prop := o+n ≤ p ∨ p+m ≤ o

abbrev Separated (u : Input) (a b : Location) : Prop :=
  Apart (a.obj.off u.obj) a.obj.size (b.obj.off u.obj) b.obj.size ∧
  Apart (a.exe.off u.exe) a.exe.size (b.exe.off u.exe) b.exe.size ∧
  Apart a.exe.addr a.exe.size b.exe.addr b.exe.size

/-- All source definitions must be accounted for, including non-public
    ones. External calls and data definitions are outside this profile. -/
def Covers (u : Input) (d : Def) : Prop :=
  (∃ ef, d.2 = .Gfun (.External ef)) ∨
  ∃ (fn : Asm.Function) (s : Location),
    d.2 = .Gfun (.Internal fn) ∧ Located u d.1 s ∧ Body u s fn.fn_code ∧
    ∀ id t, Located u id t → id ≠ d.1 → Separated u s t

def checkApart (u : Input) (id : Ident) (s : Location) : Bool :=
  (definedIds u.program).all fun other =>
    if other = id then true else
      match locate u other with
      | some ⟨t,_⟩ => decide (Separated u s t)
      | none => false

theorem checkApart_sound {u id s} (h : checkApart u id s = true) :
    ∀ j t, Located u j t → j ≠ id → Separated u s t := by
  intro j t ht hj
  have h' := List.all_eq_true.mp h j ht.1
  simp only [if_neg hj] at h'
  split at h'
  next v hv _ =>
    rw [← hv.unique ht]
    exact of_decide_eq_true h'
  next => contradiction

def checkDef (u : Input) (d : Def) : Bool :=
  match d.2, locate u d.1 with
  | .Gfun (.Internal fn), some ⟨s,_⟩ => checkBody u s fn.fn_code && checkApart u d.1 s
  | .Gfun (.External _), _ => true
  | _, _ => false

theorem checkDef_sound {u d} (h : checkDef u d = true) : Covers u d := by
  unfold checkDef at h
  split at h
  next fn s hs he _ =>
    have ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
    exact .inr ⟨fn,s,he,hs,checkBody_sound hb,checkApart_sound ha⟩
  next => exact .inl ⟨_, by assumption⟩
  next => contradiction

abbrev Shape (name : Ident → String) (p : Asm.program) : Prop :=
  p.prog_main ∈ definedIds p ∧ name p.prog_main = "main" ∧
  p.prog_main ∈ p.prog_public ∧ (prog_defs_names p).Nodup ∧
  ((prog_defs_names p).map name).Nodup

/-- File-content guarantee for the expanded Asm passed to PrintAsm. No
    assumption on the producer of either byte array. In particular ET_DYN
    is checked at link-time addresses, before any dynamic loader writes. -/
structure Valid (name : Ident → String) (p : Asm.program) (obj exe : ByteArray) : Prop where
  object : Header obj false
  image : Header exe true
  shape : Shape name p
  covers : ∀ d ∈ p.prog_defs, Covers ⟨name,p,obj,exe⟩ d

def validate (name : Ident → String) (p : Asm.program) (obj exe : ByteArray) : Bool :=
  decide (Header obj false) && decide (Header exe true) && decide (Shape name p) &&
    p.prog_defs.all (checkDef ⟨name,p,obj,exe⟩)

theorem validate_sound {name : Ident → String} {p : Asm.program} {obj exe : ByteArray}
    (h : validate name p obj exe = true) : Valid name p obj exe := by
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,fun d hd => checkDef_sound (h.2 d hd)⟩

/-- Every accepted pair contains a validated, mapped main. This is evidence
    for a function, independent of how a runtime arranges to invoke it. -/
theorem Valid.main {name p obj exe} (h : Valid name p obj exe) :
    ∃ (fn : Asm.Function) (s : Location),
      (p.prog_main, .Gfun (.Internal fn)) ∈ p.prog_defs ∧
      Located ⟨name,p,obj,exe⟩ p.prog_main s ∧
      Body ⟨name,p,obj,exe⟩ s fn.fn_code := by
  obtain ⟨⟨id,d⟩,hd,he⟩ := List.mem_map.mp h.shape.1
  change id = _ at he
  subst id
  obtain ⟨hd,hi⟩ := List.mem_filter.mp hd
  rcases h.covers _ hd with ⟨ef,he⟩ | ⟨fn,s,he,hl,hb,_⟩
  · change d = _ at he
    subst d
    contradiction
  change d = _ at he
  subst d
  exact ⟨fn,s,hd,hl,hb⟩

end LCC.Binary
