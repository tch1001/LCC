/-
  Units with external functions give the same value and events for every
  choice of the atoms of tags and fields.
-/
import LCC.Cparser.ObjectAtomsRun
import LCC.Cparser.ObjectLink

namespace LCC.Cparser.CSemantics.Objects

variable {σ : Ident → Ident} {a b : String → Ident} {N N' : Names}

theorem recolor_signature (ts : List Ctypes.type) (r : Ctypes.type) (cc : CallingConvention) :
    Ctypes.signature_of_type (recolorList σ ts) (recolor σ r) cc =
      Ctypes.signature_of_type ts r cc := by
  have arg : ∀ t, Ctypes.argtype_of_type (recolor σ t) = Ctypes.argtype_of_type t := by
    intro t; cases t <;> try rfl
    all_goals rename_i s g x; cases s <;> try cases g
    all_goals rfl
  have ret : Ctypes.rettype_of_type (recolor σ r) = Ctypes.rettype_of_type r := by
    cases r <;> try rfl
    all_goals rename_i s g x; cases s <;> try cases g
    all_goals rfl
  rw [Ctypes.signature_of_type, Ctypes.signature_of_type, recolorList_map, List.map_map, ret]
  congr 1
  exact List.map_congr_left fun t _ => arg t

theorem NamesRel.callWith (hN : NamesRel σ a b N N') (hr : Recoloring σ a b) (X : Model)
    (Λ : Layout) (code : Block → Option Callee) :
    ∀ n, OracleEq σ (callWith X N Λ code n) (callWith X N' Λ code n)
  | 0 => fun _ _ _ _ => rfl
  | n + 1 => fun c t vs m => by
      refine bind_next fun f => ?_
      cases f with
      | defined f =>
          have : (funType N' f == some (recolor σ t)) = (funType N f == some t) := by
            rw [funType, hN.type, ← funType]
            cases funType N f with
            | none => rfl
            | some u => exact recolor_beq hr u t
          simp only [this, hN.runFun hr Λ (NamesRel.callWith hN hr X Λ code n)]
      | external x u =>
          have : (N'.type u == some (recolor σ t)) = (N.type u == some t) := by
            rw [hN.type]
            cases N.type u with
            | none => rfl
            | some u => exact recolor_beq hr u t
          simp only [this]
          cases t <;> try rfl
          simp only [recolor, recolor_signature]

theorem NamesRel.runLinked (hN : NamesRel σ a b N N') (hr : Recoloring σ a b) (X : Model) (n : Nat)
    (p : C.program) : runLinked X n p N' = runLinked X n p N := by
  have := hN.names hr p
  simp only [Objects.runLinked, link]
  revert this
  generalize Objects.names p N = x
  generalize Objects.names p N' = y
  rintro (_ | h)
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, h.place hr, Option.bind_assoc]
    congr 1; funext os
    congr 1; funext r
    simp only [Option.pure_def, Option.bind_some, runLinkedMain,
      h.runFun hr _ (h.callWith hr _ _ _ _)]

/-- What does not change under a renaming of tags is the same for all
    distinct atoms. -/
theorem Distinct.invariant {α : Type} {F : Names → α}
    (inv : ∀ {σ a b N N'}, NamesRel σ a b N N' → Recoloring σ a b → F N' = F N)
    (h : Distinct N) (h' : Distinct N') : F N = F N' := by
  have key : ∀ {N : Names}, Distinct N → F N = F { atom := N.atom } := by
    intro N h
    have hσ : ∀ i j : Pos, N.tag (i.toNat - 1) = N.tag (j.toNat - 1) → i = j := by
      intro i j e
      have := h.tag e
      have hi := Pos.toNat_pos i
      have hj := Pos.toNat_pos j
      rw [← Pos.ofNat2_toNat i, ← Pos.ofNat2_toNat j]
      congr 1
      omega
    refine inv (σ := fun i => N.tag (i.toNat - 1)) (a := N.atom) (b := N.atom)
      (h.numbered.rel h fun i => ?_) ⟨fun {i j} => hσ i j, h.atom, h.atom⟩
    show N.tag i = N.tag ((Pos.ofNat2 (i + 1)).toNat - 1)
    rw [Pos.toNat_ofNat2 _ (by omega), Nat.add_sub_cancel]
  rw [key h, key h']
  exact (inv (h.numbered.rel (σ := id) h'.numbered fun _ => rfl) ⟨fun e => e, h.atom, h'.atom⟩).symm

/-- **Two choices of distinct atoms give the same value and events.** -/
theorem runLinked_atoms (h : Distinct N) (h' : Distinct N') (X : Model) (n : Nat) (p : C.program) :
    runLinked X n p N = runLinked X n p N' :=
  h.invariant (F := fun N => runLinked X n p N) (fun hN hr => hN.runLinked hr X n p) h'

theorem Behaves.atoms (h : Distinct N) (h' : Distinct N') {X : Model} {p : C.program} {t : Trace}
    {r : Int32} : Behaves X p t r N ↔ Behaves X p t r N' := by
  simp only [Behaves, runLinked_atoms h h']

end LCC.Cparser.CSemantics.Objects
