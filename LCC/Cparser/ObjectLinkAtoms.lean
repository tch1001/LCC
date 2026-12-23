/-
  Units with external functions do not depend on the atoms of tags and
  fields either, and a unit that needs no external function behaves as
  `runProgram` says, without events.
-/
import LCC.Cparser.ObjectAtomsRun
import LCC.Cparser.ObjectLinkProof

namespace LCC.Cparser.CSemantics.Objects

/-! ## Atoms -/

section
variable {σ : Ident → Ident} {a b : String → Ident} {N N' : Names}

theorem recolor_argtype (t : Ctypes.type) : Ctypes.argtype_of_type (recolor σ t) = Ctypes.argtype_of_type t := by
  cases t <;> rfl

theorem recolor_signature (ts : List Ctypes.type) (t : Ctypes.type) (cc : CallingConvention) :
    Ctypes.signature_of_type (recolorList σ ts) (recolor σ t) cc = Ctypes.signature_of_type ts t cc := by
  have h : Ctypes.rettype_of_type (recolor σ t) = Ctypes.rettype_of_type t := by cases t <;> rfl
  have h' : (recolorList σ ts).map Ctypes.argtype_of_type = ts.map Ctypes.argtype_of_type := by
    rw [recolorList_map, List.map_map]
    exact List.map_congr_left fun t _ => recolor_argtype t
  simp only [Ctypes.signature_of_type, h, h']

variable (hr : Recoloring σ a b) (hN : NamesRel σ a b N N')
include hr hN

theorem NamesRel.callWith (X : Model) (Λ : Layout) (code : Block → Option Callee) :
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
        dsimp only
        rw [this, hN.runFun hr Λ (NamesRel.callWith X Λ code n)]
      | external name u =>
        have : (N'.type u == some (recolor σ t)) = (N.type u == some t) := by
          rw [hN.type]
          cases N.type u with
          | none => rfl
          | some u => exact recolor_beq hr u t
        dsimp only
        rw [this]
        cases t <;> first | rfl | (simp only [recolor, recolor_signature])

theorem NamesRel.runLinked (X : Model) (n : Nat) (p : C.program) :
    runLinked X n p N' = runLinked X n p N := by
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
    simp only [Option.pure_def, Option.bind_some, runLinkedMain, h.runFun hr _ (h.callWith hr X _ _ _)]

end

/-- **Two choices of distinct atoms give the same behavior.** -/
theorem runLinked_atoms {N N' : Names} (h : Distinct N) (h' : Distinct N') (X : Model) (n : Nat)
    (p : C.program) : runLinked X n p N = runLinked X n p N' := by
  have key : ∀ {N : Names}, Distinct N → runLinked X n p N = runLinked X n p { atom := N.atom } :=
    fun h => (h.numbered_rel).2.runLinked h.numbered_rel.1 X n p
  rw [key h, key h']
  have := h.numbered.rel (σ := id) h'.numbered fun _ => rfl
  exact (this.runLinked ⟨fun e => e, h.atom, h'.atom⟩ X n p).symm

theorem Behaves.atoms {N N' : Names} (h : Distinct N) (h' : Distinct N') {X : Model} {p : C.program}
    {t : Trace} {r : Int32} : Behaves X p t r N ↔ Behaves X p t r N' := by
  simp only [Behaves, runLinked_atoms h h']

/-! ## Units without external functions -/

theorem objects_defined : ∀ {p : C.program} {os : List Object}, objects p = some os →
    ∀ o ∈ os, ∀ id t, o ≠ .external id t := by
  intro p
  fun_induction objects p with
  | case1 => intro _ h; cases h; intro _ h; cases h
  | case2 f _ gs ih =>
    intro _ h
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro o ho id t
    rcases List.mem_cons.mp ho with rfl | ho
    · intro h; cases h
    · exact ih hs o ho id t
  | case3 => assumption
  | case4 => assumption
  | case5 _ _ _ _ _ _ _ _ ih =>
    intro _ h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨os, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro o ho id t
    rcases List.mem_cons.mp ho with rfl | ho
    · intro h; cases h
    · exact ih hs o ho id t
  | case10 => intro _ h; cases h
  | _ => assumption

theorem calleeAt_defined {gs : List Block} {os : List Object} (h : ∀ o ∈ os, ∀ id t, o ≠ .external id t) :
    calleeAt (gs.zip os) = fun b => (functionAt (gs.zip os) b).map .defined := by
  funext b
  unfold calleeAt functionAt
  cases hl : (gs.zip os).lookup b with
  | none => rfl
  | some o =>
    cases o with
    | function | «variable» => rfl
    | external id t =>
      have : (b, Object.external id t) ∈ gs.zip os := by
        clear h
        generalize gs.zip os = l at hl
        induction l with
        | nil => cases hl
        | cons x l ih =>
          obtain ⟨c, o⟩ := x
          rw [List.lookup_cons] at hl
          split at hl
          · rename_i hb; cases hl; rw [beq_iff_eq] at hb; rw [hb]; exact .head _
          · exact .tail _ (ih hl)
      exact absurd rfl (h _ (List.of_mem_zip this).2 id t)

/-- A unit that calls only its own functions gives the result of `runProgram`. -/
theorem runLinked_defined (X : Model) (n : Nat) {p : C.program} (N : Names) {os : List Object}
    (ho : objects p = some os) (he : externals p os = []) :
    (runLinked X n p N).map (·.1) = runProgram n p N := by
  simp only [runLinked, runProgram, link, image, ho, he, List.append_nil, Option.bind_eq_bind,
    Option.bind_some, Option.bind_assoc]
  cases names p N with
  | none => rfl
  | some N =>
    simp only [Option.bind_some]
    cases place N os with
    | none => rfl
    | some r =>
      obtain ⟨gs, Λ, m⟩ := r
      simp only [Option.bind_some, Option.pure_def, calleeAt_defined (objects_defined ho)]
      cases mains p with
      | nil => rfl
      | cons f fs =>
        cases fs with
        | cons => rfl
        | nil =>
          simp only [runLinkedMain, runMain, callWith_defined]
          cases runFun N Λ (call N Λ (functionAt (gs.zip os)) n) n f [] m with
          | none => rfl
          | some r => obtain ⟨v, m', L⟩ := r; cases v <;> rfl

end LCC.Cparser.CSemantics.Objects
