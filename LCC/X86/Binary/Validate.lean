/- Closed integer profile for translation validation of system-assembled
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
    ones. External calls fail closed. Data must be initialized integer
    objects with separate ranges in both files and the linked image. -/
def Covers (u : Input) (d : Def) : Prop :=
  (∃ ef, d.2 = .Gfun (.External ef)) ∨
  (∃ v s, d.2 = .Gvar v ∧ DataAt u d.1 s ∧ Initialized u v s ∧
    (∀ id t, Located u id t → id ≠ d.1 → Separated u s t) ∧
    ∀ id t, DataAt u id t → id ≠ d.1 → Separated u s t) ∨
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

def checkDataApart (u : Input) (id : Ident) (s : Location) : Bool :=
  (variableIds u.program).all fun other =>
    if other = id then true else
      match locateData u other with
      | some ⟨t,_⟩ => decide (Separated u s t)
      | none => false

theorem checkDataApart_sound {u id s} (h : checkDataApart u id s = true) :
    ∀ j t, DataAt u j t → j ≠ id → Separated u s t := by
  intro j t ht hj
  have h' := List.all_eq_true.mp h j ht.1
  simp only [if_neg hj] at h'
  split at h'
  next v hv _ =>
    rw [← hv.unique ht]
    exact of_decide_eq_true h'
  next => contradiction

def checkVariable (u : Input) (id : Ident) (v : Globvar Unit) : Bool :=
  match locateData u id with
  | some ⟨s,_⟩ => checkInitial u v s && checkApart u id s && checkDataApart u id s
  | none => false

def checkDef (u : Input) (d : Def) : Bool :=
  match d.2, locate u d.1 with
  | .Gfun (.Internal fn), some ⟨s,_⟩ => checkBody u s fn.fn_code && checkApart u d.1 s
  | .Gfun (.External _), _ => true
  | .Gvar v, _ => checkVariable u d.1 v
  | _, _ => false

theorem checkDef_sound {u d} (h : checkDef u d = true) : Covers u d := by
  unfold checkDef at h
  split at h
  next fn s hs he _ =>
    have ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp h
    exact .inr (.inr ⟨fn,s,he,hs,checkBody_sound hb,checkApart_sound ha⟩)
  next => exact .inl ⟨_, by assumption⟩
  next =>
    unfold checkVariable at h
    split at h
    next s hs _ =>
      simp only [Bool.and_eq_true] at h
      exact .inr (.inl ⟨_,s,by assumption,hs,checkInitial_sound h.1.1,
        checkApart_sound h.1.2,checkDataApart_sound h.2⟩)
    next => contradiction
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
  rcases h.covers _ hd with ⟨ef,he⟩ | ⟨v,_,he,_⟩ | ⟨fn,s,he,hl,hb,_⟩
  · change d = _ at he
    subst d
    contradiction
  · change d = _ at he
    subst d
    contradiction
  change d = _ at he
  subst d
  exact ⟨fn,s,hd,hl,hb⟩

theorem Valid.variable {name p obj exe id} {v : Globvar Unit}
    (h : Valid name p obj exe)
    (hd : (id, Globdef.Gvar v) ∈ p.prog_defs) :
    ∃ s, DataAt ⟨name,p,obj,exe⟩ id s ∧ Initialized ⟨name,p,obj,exe⟩ v s := by
  rcases h.covers _ hd with ⟨_,he⟩ | ⟨v',s,he,hl,hb,_⟩ | ⟨_,_,he,_⟩
  · cases he
  · injection he with h'
    subst v'
    exact ⟨s,hl,hb⟩
  · cases he

end LCC.Binary
