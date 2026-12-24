/-
  Compound literals and their normal form. The assignments of `initial` refer
  to the new object as `origin`, those of the normal form to the local object
  `σ` for it. Both do the same (`part_sim`, `zeros_sim`). `chain` runs the
  assignments and gives the address of the object.
-/
import LCC.Cparser.ObjectTempExpr

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block)
open Ctypes (access_mode)
open Scalars (Fits)

variable {E S T U : Block → Prop} {X Y : Log} {w u : World} {Γ Γ' : Ctx} {base : Plan} {k : Nat} {σ : C.ident}

/-! ## The object -/

@[simp] theorem into_etyp : ∀ e : C.exp, (into σ e).etyp = e.etyp
  | .mk d t => by cases d <;> rfl

theorem into_reading {σ : C.ident} : ∀ {e : C.exp}, reading (into σ e) = reading e
  | .mk (.EVar _) _ | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.ECall _ _) _
  | .mk (.ECompound _ _) _ | .mk (.EConditional _ _ _) _ => by simp only [into, reading]
  | .mk (.EUnop _ e) _ | .mk (.ECast _ e) _ => by simp only [into, reading, into_reading]
  | .mk (.EBinop _ a b _) _ => by simp only [into, reading, into_reading]

theorem fixed_into : ∀ {e : C.exp}, fixed (into σ e) = fixed e
  | .mk (.EUnop op e) t => by
      cases op <;> simp only [into, fixed]
      exact fixed_into
  | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.EVar _) _
  | .mk (.ECompound _ _) _ | .mk (.ECast _ _) _ | .mk (.EConditional _ _ _) _ | .mk (.ECall _ _) _
  | .mk (.EBinop _ _ _ _) _ => rfl

theorem parts_dot {path : C.exp} (h : parts path) (f : C.field) : parts (dot path f) := h

theorem parts_index {path : C.exp} (h : parts path) (i : Nat) (t : C.typ) : parts (index path i t) := by
  simp only [index, parts, h, Objects.number, Bool.and_self]

theorem into_eval {Γ₁ Γ₂ : Ctx} (hN : Γ₂.names = Γ₁.names) (hf : Γ₂.find σ.stamp = Γ₁.find origin.stamp) :
    ∀ (e : C.exp), parts e → ∀ m, Objects.eval Γ₂ m (into σ e) = Objects.eval Γ₁ m e
  | .mk (.EVar id) t, h, m => by
      simp only [parts, isOrigin, beq_iff_eq] at h
      simp only [into, Objects.eval, h, hf]
  | .mk (.EConst c) t, h, m => by
      cases c with
      | CInt | CFloat | CEnum => simp only [into, Objects.eval]
      | _ => simp [parts] at h
  | .mk (.EUnop op e) t, h, m => by
      simp only [parts] at h
      simp only [into, Objects.eval, Ctx.type, into_etyp, hN, into_eval hN hf e h]
  | .mk (.ECast u e) t, h, m => by
      simp only [parts] at h
      simp only [into, Objects.eval, Ctx.type, into_etyp, hN, into_eval hN hf e h]
  | .mk (.EBinop op a b u) t, h, m => by
      simp only [parts, Bool.and_eq_true] at h
      simp only [into, Objects.eval, Ctx.type, into_etyp, hN, into_eval hN hf a h.1, into_eval hN hf b h.2]
  | .mk (.ESizeof _) _, h, _ | .mk (.EAlignof _) _, h, _ | .mk (.ECompound _ _) _, h, _
  | .mk (.EConditional _ _ _) _, h, _ | .mk (.ECall _ _) _, h, _ => by simp [parts] at h

theorem into_perform {Γ₁ Γ₂ : Ctx} (hN : Γ₂.names = Γ₁.names)
    (hf : Γ₂.find σ.stamp = Γ₁.find origin.stamp) : ∀ (es : List C.exp), es.all parts → ∀ m,
      Objects.perform Γ₂ (es.map (into σ)) m = Objects.perform Γ₁ es m
  | [], _, _ => rfl
  | e :: es, h, m => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, Objects.perform, Objects.value, Ctx.type, into_etyp, hN,
        into_eval hN hf e h.1, into_perform hN hf es h.2]

/-- An activation with one object and nothing else. -/
def alone (N : Names) (b : Block) (n : Int) : Ctx :=
  ⟨N, ⟨fun _ => none, fun _ => none⟩, fun _ _ _ _ => none, [(origin.stamp, b, n)]⟩

theorem alone_find (N : Names) (b : Block) (n : Int) : (alone N b n).find origin.stamp = some b := by
  simp [alone, Ctx.find]

theorem only_find (Γ : Ctx) (b : Block) (n : Int) : (Ctx.only Γ b n).find origin.stamp = some b := by
  simp [Ctx.only, Ctx.find]

theorem alone_rel {N : Names} {b b' : Block} {n : Int} (hb : w.maps b b')
    (hp : Mem.Owns w.right b' n) :
    CtxRel w (alone N b n) (alone N b' n) where
  names := rfl
  layout := ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  call := fun _ _ _ _ _ _ _ _ _ => .none
  slots := .cons ⟨rfl, hb, rfl, hp⟩ .nil

/-- What the function knows about the object. No name and no string stands for it. -/
structure Known (w : World) (Γ Γ' : Ctx) (σ : C.ident) (b b' : Block) (n : Int) : Prop where
  maps : w.maps b b'
  slot : Γ'.slots.lookup σ.stamp = some (b', n)
  others : ∀ i, Γ.find i ≠ some b
  strings : ∀ l, Γ.layout.literal l ≠ some b

theorem Known.mono (h : Known w Γ Γ' σ b b' n) (hu : Ext w u) : Known u Γ Γ' σ b b' n :=
  ⟨hu.maps h.maps, h.slot, h.others, h.strings⟩

theorem Known.find (h : Known w Γ Γ' σ b b' n) : Γ'.find σ.stamp = some b' := by
  simp only [Ctx.find, h.slot]

variable {b b' : Block} {n : Int}

theorem Known.rel (h : Known w Γ Γ' σ b b' n) (hΓ : CtxT w Γ Γ') : CtxRel w (alone Γ.names b n) (alone Γ.names b' n) :=
  alone_rel h.maps (hΓ.own _ _ h.slot)

/-- A part of the object, on both sides. -/
theorem part_sim (hΓ : CtxT w Γ Γ') (h : Known w Γ Γ' σ b b' n) {e : C.exp} (he : parts e) :
    Sim w ItemRel (Objects.eval (Ctx.only Γ b n) w.left e) (Objects.eval Γ' w.right (into σ e)) := by
  rw [← into_eval (Γ₁ := Ctx.only Γ b n) (Γ₂ := alone Γ.names b n) (σ := origin) rfl
      (by rw [alone_find, only_find]) e he,
    into_eval (Γ₁ := alone Γ.names b' n) (Γ₂ := Γ') hΓ.names.symm (by rw [alone_find, h.find]) e he,
    ← into_eval (Γ₁ := alone Γ.names b' n) (Γ₂ := alone Γ.names b' n) (σ := origin) rfl rfl e he]
  exact eval_sim _ w _ _ (h.rel hΓ)

theorem zeros_sim (hΓ : CtxT w Γ Γ') (h : Known w Γ Γ' σ b b' n) {es : List C.exp} (he : es.all parts) :
    Sim w Same (Objects.perform (Ctx.only Γ b n) es w.left) (Objects.perform Γ' (es.map (into σ)) w.right) := by
  rw [← into_perform (Γ₁ := Ctx.only Γ b n) (Γ₂ := alone Γ.names b n) (σ := origin) rfl
      (by rw [alone_find, only_find]) es he,
    into_perform (Γ₁ := alone Γ.names b' n) (Γ₂ := Γ') hΓ.names.symm (by rw [alone_find, h.find]) es he,
    ← into_perform (Γ₁ := alone Γ.names b' n) (Γ₂ := alone Γ.names b' n) (σ := origin) rfl rfl es he]
  exact perform_sim _ w (h.rel hΓ)

/-- A fixed part has the same place in every memory. -/
theorem part_fits (hN : Γ.names = Γ'.names) (h : Known w Γ Γ' σ b b' n) : ∀ {e : C.exp}, parts e → fixed e →
    ∃ r r' : Option Item, (∀ m, Objects.eval (Ctx.only Γ b n) m e = r.map fun i => (i, m, [])) ∧
      (∀ m, Objects.eval Γ' m (into σ e) = r'.map fun i => (i, m, [])) ∧ Fits (ItemRel w) r r'
  | .mk (.EVar id) _, he, _ => by
      simp only [parts, isOrigin, beq_iff_eq] at he
      refine ⟨some (.place b POfs.zero), some (.place b' POfs.zero), fun m => ?_, fun m => ?_, .some (.place h.maps)⟩
      · simp only [Objects.eval, he, only_find]; rfl
      · simp only [into, Objects.eval, h.find]; rfl
  | .mk (.EUnop (.Odot f) e) _, he, hf => by
      obtain ⟨r, r', hr, hr', hf⟩ := part_fits hN h (e := e) (by simpa only [parts] using he)
        (by simpa only [fixed] using hf)
      refine ⟨Γ.type e >>= fun t => r >>= Item.member Γ.names.toComposites f t,
        Γ.type e >>= fun t => r' >>= Item.member Γ.names.toComposites f t, fun m => ?_, fun m => ?_, ?_⟩
      · simp only [Objects.eval, hr, evalUnary, show (Ctx.only Γ b n).type e = Γ.type e from rfl,
          show (Ctx.only Γ b n).names = Γ.names from rfl]
        cases Γ.type e with
        | none => rfl
        | some t => cases r with
          | none => rfl
          | some i =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Item.member]
            cases i.base with
            | none => rfl
            | some p =>
              simp only [Option.bind_some]
              cases Objects.member Γ.names.toComposites f t p.1 p.2 <;> rfl
      · simp only [into, Objects.eval, hr', evalUnary, Ctx.type, into_etyp, ← hN]
        cases Γ.names.type e.etyp with
        | none => rfl
        | some t => cases r' with
          | none => rfl
          | some i =>
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Item.member]
            cases i.base with
            | none => rfl
            | some p =>
              simp only [Option.bind_some]
              cases Objects.member Γ.names.toComposites f t p.1 p.2 <;> rfl
      · refine Fits.step fun t _ => hf.bind fun _ _ hi => ?_
        refine (base_fits hi).bind ?_
        rintro ⟨b, o⟩ ⟨b', _⟩ ⟨hb, rfl⟩
        exact member_fits hb _ _ _

/-! ## The address -/

theorem chain_etyp (t : C.typ) (es : List C.exp) : (chain σ t es).etyp = .TPtr t [] := by
  cases es <;> rfl

theorem chain_eval {t : C.typ} {ct : Ctypes.type} (ht : Γ.names.type t = some ct) (hσ : Γ.find σ.stamp = some b) :
    ∀ {es : List C.exp} {m m' : Mem} {L : Log}, Objects.perform Γ es m = some ((), m', L) →
      Objects.eval Γ m (chain σ t es) = some (.value (.Vptr b POfs.zero), m', settle L)
  | [], m, m', L, h => by
      cases h
      simp only [chain, Objects.eval, Ctx.type, mk_etyp, ht, hσ, evalUnary]; rfl
  | e :: es, m, m', L, h => by
      obtain ⟨v, m₁, A, B, h₁, h₂, rfl⟩ := perform_cons.mp h
      obtain ⟨te, hte⟩ := value_type h₁
      rw [value_iff hte] at h₁
      have hp : Γ.type (chain σ t es) = some (.Tpointer ct Ctypes.noattr) := by
        simp only [Ctx.type, chain_etyp, Names.type, ht]; rfl
      simp only [chain, Objects.eval, hte, hp, Option.bind_eq_bind, Option.bind_some]
      refine (comma_iff.mpr ⟨v, m₁, A, _, _, h₁, by rw [chain_eval ht hσ h₂]; exact load_value .., rfl, ?_⟩)
      rw [settle_append]

/-- The normal form of a literal denotes the object `σ`. -/
theorem literal_eval {t ty : C.typ} {ct : Ctypes.type} (ht : Γ.names.type t = some ct)
    (hσ : Γ.find σ.stamp = some b) {es : List C.exp} {m m' : Mem} {L : Log}
    (h : Objects.perform Γ es m = some ((), m', L)) :
    Objects.eval Γ m (.mk (.EUnop .Oderef (chain σ t es)) ty) = some (.place b POfs.zero, m', settle L) := by
  have hp : Γ.type (chain σ t es) = some (.Tpointer ct Ctypes.noattr) := by
    simp only [Ctx.type, chain_etyp, Names.type, ht]; rfl
  simp only [Objects.eval, hp, chain_eval ht hσ h, evalUnary, Option.bind_eq_bind, Option.bind_some, load_value]
  rfl

theorem assign_value {K : Composites} {s t : Ctypes.type} {q : Option Ctypes.type} {l : Option (Out Item)}
    {r : Mem → Option (Out Item)} {i : Item} {m : Mem} (h : evalBinary K .Oassign s t q l r = some (i, m, X)) :
    ∃ v, i = .value v := by
  simp only [evalBinary, Scalars.binary] at h
  obtain ⟨⟨j, _, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h; exact ⟨_, rfl⟩

theorem perform_one {e : C.exp} {t : Ctypes.type} {v : Val} {m m' : Mem} (ht : Γ.type e = some t)
    (h : Objects.eval Γ m e = some (.value v, m', X)) : Objects.perform Γ [e] m = some ((), m', X) :=
  perform_cons.mpr ⟨v, m', X, [], by rw [value_iff ht, h, load_value], rfl, by simp⟩

/-- Assignments in a row. The objects of the later ones come first. -/
theorem perform_then {xs ys : List C.typ} {r : Option (Out Unit)} {q : Mem → Option (Out Unit)}
    {es es' : List C.exp} (_ : CtxT w Γ Γ')
    (h₁ : SimT no (Sites Γ' base (k + xs.length) ys.length) w Same r (Objects.perform Γ' es w.right))
    (h₂ : NextT no (Sites Γ' base (k + xs.length) ys.length) (Sites Γ' base k xs.length) w Same q
      (Objects.perform Γ' es')) :
    SimT no (Sites Γ' base k (xs ++ ys).length) w Same (r >>= fun o => after o.2.2 (q o.2.1))
      (Objects.perform Γ' (es ++ es') w.right) := by
  intro o ho
  obtain ⟨⟨_, _, X⟩, hr, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨_, _, Y⟩, hq, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  obtain ⟨⟨_, _, X'⟩, h₃, u, hu, rfl, rfl, hX, _⟩ := h₁ _ hr
  obtain ⟨⟨_, _, Y'⟩, h₄, u₂, hu₂, h₅, rfl, hY, _⟩ := h₂ u X hu _ hq
  exact ⟨_, perform_append.mpr ⟨_, _, _, h₃, h₄, rfl⟩, u₂, hu.then hu₂ snd_sites fst_sites (by marks) (by marks),
    h₅, rfl, (hX.ext hu₂.toExt).append hY, rfl⟩

end LCC.Cparser.CSemantics.Objects.Temp
