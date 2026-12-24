/-
  The typed evaluation of an expression gives a meaning, without an
  evaluation order, to the tree that C2C makes from it.
-/
import LCC.Cfrontend.C2CObjectReach

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local
open Scalars (one stepOp)
open Mem (valid_block)

/-- The site provides what the typed context does. `good` holds of the
    memories during the evaluation, and `closed` of the arguments that it
    passes, whose pointers are to blocks that exist. -/
structure Serves (S : Site) (K : Scope) (Γ : Ctx) (good : Mem → Prop)
    (closed : Mem → List Val → Prop) : Prop where
  eval : ∀ {m e i m₁ Z}, good m → eval Γ m e = some (i, m₁, Z) → good m₁
  args : ∀ {m es ts vs m₁ Z}, good m → evalArgs Γ m es ts = some (vs, m₁, Z) →
    good m₁ ∧ closed m₁ vs
  local_ : Local S
  names : K.names = Γ.names
  env : S.env = Γ.names.env
  name : ∀ {id : C.ident} {t a b}, K.name id t = some a → Γ.find id.stamp = some b → S.find a t b
  literal : ∀ {c t a b}, K.literal c = some a → Γ.layout.literal c = some b → S.find a t b
  call : ∀ {b t vs m v m₁ Z}, closed m vs → Γ.call b t vs m = some (v, m₁, Z) →
    Reach S m (fun σ σ' X W T => S.call b t vs σ v σ' X W T) m₁ Z
  /-- A computation without a conflict does not know the blocks that were created before it. -/
  unseen : ∀ {m m₁ m₂ X Y t e v}, good m → Past m m₁ X → rvalue Γ.names.toComposites t (CSemantics.Objects.eval Γ m₁ e) = some (v, m₂, Y) →
    apart X Y → Unseen m m₁ Y
  unseenArgs : ∀ {m m₁ m₂ X Y es ts vs}, good m → Past m m₁ X → evalArgs Γ m₁ es ts = some (vs, m₂, Y) →
    apart X Y → Unseen m m₁ Y
  variant : ∀ {id : C.ident} {us a u t b vs m v m₁ Z}, K.variant id us = some (a, u) →
    Γ.find id.stamp = some b → Γ.call b t vs m = some (v, m₁, Z) →
    ∃ b' r cc, S.find a u b' ∧ u = .Tfunction us r cc ∧ Γ.call b' u vs m = some (v, m₁, Z)
  absolute : ∀ {f : C.exp}, K.absolute f = true → ∃ id ty, f = .mk (.EVar id) ty ∧
    (∃ ts r cc, Γ.names.type ty = some (.Tfunction ts r cc)) ∧
    ∀ {b t vs m v m₁ Z}, Γ.find id.stamp = some b → Γ.call b t vs m = some (v, m₁, Z) →
      (∃ cc, t = .Tfunction [.Tfloat .F64 noattr] (.Tfloat .F64 noattr) cc) ∧
      (∀ x, vs = [.Vfloat x] → v = .Vfloat x.abs) ∧ m₁ = m ∧ events Z = []

variable {S : Site} {good : Mem → Prop} {closed : Mem → List Val → Prop} {j : Val.Meminj} {K : Scope} {Γ : Ctx} {m m₁ : Mem} {Z : Log}

/-- The converted expression denotes the item of the typed semantics. -/
def Shows (S : Site) (j : Val.Meminj) (m : Mem) (x : Side) (i : Item) (m₁ : Mem) (Z : Log) : Prop :=
  match i with
  | .value v => ∃ r, x = .right r ∧ Reach S m (fun σ σ' X W T => Den S j σ .RV r v σ' X W T) m₁ Z
  | i => ∃ l b o f, x = .left l ∧ spot i = some (b, o, f) ∧ Typed (calm (typeof l)) f ∧
      Reach S m (fun σ σ' X W T => Den S j σ (.LV f) l (.Vptr b o) σ' X W T) m₁ Z

/-- A result of an evaluation, if there is one, belongs to the tree. -/
def Fine (S : Site) (j : Val.Meminj) (m : Mem) (x : Side) (r : Option (Out Item)) : Prop :=
  ∀ i m₁ Z, r = some (i, m₁, Z) → Shows S j m x i m₁ Z

/-- The memory after an evaluation. -/
def Ends (good : Mem → Prop) (r : Option (Out Item)) : Prop :=
  ∀ i m₁ Z, r = some (i, m₁, Z) → good m₁

theorem Ends.load {N : Composites} {r : Option (Out Item)} {t : Ctypes.type} {v : Val}
    (h : Ends good r) (hr : load N t r = some (v, m₁, Z)) : good m₁ :=
  let ⟨_, _, _, hi, _⟩ := load_iff.mp hr; h _ _ _ hi

theorem Ends.value {N : Composites} {r : Option (Out Item)} {t : Ctypes.type} {v : Val}
    (h : Ends good r) (hr : rvalue N t r = some (v, m₁, Z)) : good m₁ :=
  let ⟨_, _, hl, _⟩ := rvalue_iff.mp hr; h.load hl

theorem Ends.operand {N : Composites} {r : Option (Out Item)} {s t : Ctypes.type} {v : Val}
    (h : Ends good r) (hr : operand N s t r = some (v, m₁, Z)) : good m₁ := by
  unfold CSemantics.Objects.operand at hr
  split at hr
  · exact h.value hr
  · exact h.load hr

theorem join_no (W : Foot) : join W no = W := by funext b o; simp [join, no]

theorem no_join (W : Foot) : join no W = W := by funext b o; simp [join, no]

theorem bind_inv {α β : Type} {r : Option α} {k : α → Option β} {y : β} (h : r >>= k = some y) :
    ∃ x, r = some x ∧ k x = some y := Option.bind_eq_some_iff.mp h

theorem guard_inv {β : Type} {p : Prop} [Decidable p] {k : Unit → Option β} {y : β}
    (h : (guard p : Option Unit) >>= k = some y) : p ∧ k () = some y := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard, hp] using h⟩
  · simp [guard, hp] at h

/-- The use of a value has no effect. -/
theorem Reach.look {P : Effect} {t : Ctypes.type} {v : Val} {Y : Log} (h : Reach S m P m₁ Y)
    (hl : look t v = some Z) : Reach S m P m₁ (Y ++ Z) :=
  h.log (fun _ _ h => Reads.append.mpr (.inl h)) (fun _ _ h => Writes.append.mpr (.inl h))
    (by rw [events_append, events_look hl, List.append_nil])

theorem Fine.load {N : Composites} {x : Side} {r : Option (Out Item)} {t : Ctypes.type} {v : Val}
    (h : Fine S j m x r) (ht : typeof x.value = t) (hr : load N (calm t) r = some (v, m₁, Z)) :
    Reach S m (fun σ σ' X W T => Den S j σ .RV x.value v σ' X W T) m₁ Z := by
  obtain ⟨⟨i, m₂, X⟩, hi, hr⟩ := bind_inv hr
  obtain ⟨⟨w, Y⟩, hf, hr⟩ := bind_inv hr
  cases hr
  have hs := h _ _ _ hi
  have place : (∃ l b o f, x = .left l ∧ spot i = some (b, o, f) ∧ Typed (calm (typeof l)) f ∧
      Reach S m (fun σ σ' X W T => Den S j σ (.LV f) l (.Vptr b o) σ' X W T) m₁ X) →
      Reach S m (fun σ σ' X W T => Den S j σ .RV x.value v σ' X W T) m₁ (X ++ Y) := by
    rintro ⟨l, b, o, f, rfl, hi, _, hl⟩
    refine hl.seq (fetch_item hi hf) fun _ σ σ₁ σ₂ A B C D T U h₁ ⟨h₂, h₃, h₅, h₄⟩ _ => ?_
    subst h₂ h₃ h₅
    rw [join_no, List.append_nil]
    cases ht
    exact .fetch h₁ rfl h₄.still
  cases i with
  | place | bits => exact place hs
  | value u =>
    obtain ⟨r, rfl, hr⟩ := hs
    cases hf
    rwa [List.append_nil]

theorem Fine.value {N : Composites} {x : Side} {r : Option (Out Item)} {t : Ctypes.type} {v : Val}
    (h : Fine S j m x r) (ht : typeof x.value = t) (hr : rvalue N (calm t) r = some (v, m₁, Z)) :
    Reach S m (fun σ σ' X W T => Den S j σ .RV x.value v σ' X W T) m₁ Z := by
  obtain ⟨_, _, hv, hl, rfl⟩ := rvalue_iff.mp hr
  exact (h.load ht hv).look hl

theorem Fine.operand {N : Composites} {x : Side} {r : Option (Out Item)} {s t : Ctypes.type} {v : Val}
    (h : Fine S j m x r) (ht : typeof x.value = s) (hr : operand N (calm s) t r = some (v, m₁, Z)) :
    Reach S m (fun σ σ' X W T => Den S j σ .RV x.value v σ' X W T) m₁ Z := by
  unfold CSemantics.Objects.operand at hr
  split at hr
  · exact h.value ht hr
  · exact h.load ht hr

/-- An operand that denotes an object or bit-field. -/
theorem Fine.spot {x : Side} {r : Option (Out Item)} {i : Item} {l : expr}
    (h : Fine S j m x r) (hr : r = some (i, m₁, Z)) (hl : x.place = some l) (hv : ∀ v, i ≠ .value v) :
    ∃ b o f, spot i = some (b, o, f) ∧ Typed (calm (typeof l)) f ∧
      Reach S m (fun σ σ' X W T => Den S j σ (.LV f) l (.Vptr b o) σ' X W T) m₁ Z ∧
      typeof x.value = typeof l := by
  have hs := h _ _ _ hr
  cases i with
  | value v => exact (hv v rfl).elim
  | place | bits =>
    obtain ⟨l', b, o, f, rfl, hi, ht, hd⟩ := hs
    cases hl
    exact ⟨b, o, f, hi, ht, hd, rfl⟩

theorem Fine.place {x : Side} {r : Option (Out Item)} {b : Block} {o : Ptrofs} {l : expr}
    (h : Fine S j m x r) (hr : r = some (.place b o, m₁, Z)) (hl : x.place = some l) :
    Reach S m (fun σ σ' X W T => Den S j σ (.LV .Full) l (.Vptr b o) σ' X W T) m₁ Z ∧
      typeof x.value = typeof l := by
  obtain ⟨b', o', f, hi, _, hd, ht⟩ := h.spot hr hl nofun
  cases hi
  exact ⟨hd, ht⟩

theorem member_inv {N : Composites} {f : String} {t : Ctypes.type} {b : Block} {o : Ptrofs} {i : Item}
    (h : CSemantics.Objects.member N f t b o = some i) :
    ∃ d g, spot i = some (b, POfs.add o (POfs.repr d), g) ∧
      ((∃ id a co, t = .Tstruct id a ∧ PTree.get id N.env = some co ∧
          field_offset N.env (N.atom f) co.co_members = .ok (d, g)) ∨
        ∃ id a co, t = .Tunion id a ∧ PTree.get id N.env = some co ∧
          union_field_offset N.env (N.atom f) co.co_members = .ok (d, g)) := by
  unfold CSemantics.Objects.member at h
  split at h
  · obtain ⟨co, hc, h⟩ := bind_inv h
    dsimp only at h
    split at h
    · cases h; exact ⟨_, _, rfl, .inl ⟨_, _, _, rfl, hc, by assumption⟩⟩
    · cases h; exact ⟨_, _, rfl, .inl ⟨_, _, _, rfl, hc, by assumption⟩⟩
    · contradiction
  · obtain ⟨co, hc, h⟩ := bind_inv h
    dsimp only at h
    split at h
    · cases h; exact ⟨_, _, rfl, .inr ⟨_, _, _, rfl, hc, by assumption⟩⟩
    · cases h; exact ⟨_, _, rfl, .inr ⟨_, _, _, rfl, hc, by assumption⟩⟩
    · contradiction
  · contradiction

/-- A member of the object that `a` gives the address of. -/
theorem member_den {N : Composites} {f : String} {s t : Ctypes.type} {b : Block} {o : Ptrofs} {i : Item}
    {l : expr} (he : S.env = N.env) (hm : CSemantics.Objects.member N f (calm s) b o = some i)
    (hl : typeof l = s) (hc : memberTyped N.env s (N.atom f) t = true) :
    ∃ o' g, spot i = some (b, o', g) ∧ Typed (calm t) g ∧ ∀ {σ σ' : Cells} {X W : Foot} {T : Trace},
      Den S j σ (.LV .Full) l (.Vptr b o) σ' X W T →
      Den S j σ (.LV g) (.Efield (.Evalof l s) (N.atom f) t) (.Vptr b o') σ' X W T := by
  obtain ⟨d, g, hi, ⟨id, a, co, hs, h₁, h₂⟩ | ⟨id, a, co, hs, h₁, h₂⟩⟩ := member_inv hm <;>
    cases s <;> cases hs
  · refine ⟨_, g, hi, ?_, fun h => .struct (at' := _) ?_ rfl (by rw [he]; exact h₁) (by rw [he]; exact h₂)⟩
    · cases g with
      | Full => trivial
      | Bits => simpa [memberTyped, h₁, h₂, Typed] using hc
    · have := Den.fetch h hl (.copy rfl)
      rwa [join_no] at this
  · refine ⟨_, g, hi, ?_, fun h => .union (at' := _) ?_ rfl (by rw [he]; exact h₁) (by rw [he]; exact h₂)⟩
    · cases g with
      | Full => trivial
      | Bits => simpa [memberTyped, h₁, h₂, Typed] using hc
    · have := Den.fetch h hl (.copy rfl)
      rwa [join_no] at this

theorem Reach.assoc {P : Effect} {X Y Z : Log} (h : Reach S m P m₁ (X ++ (Y ++ Z))) :
    Reach S m P m₁ (X ++ Y ++ Z) := by rwa [List.append_assoc]

/-- Reading an object and storing something in it. -/
theorem read_store {N : Composites} {t : Ctypes.type} {i : Item} {b : Block} {o : Ptrofs} {f : bitfield}
    {v w w' : Val} {m₂ : Mem} {Y : Log} (hi : spot i = some (b, o, f)) (ht : Typed (calm t) f)
    (he : S.env = N.env)
    (hf : fetch N (calm t) m i = some (v, Y)) (hs : store N (calm t) i w m = some (w', m₂, Z)) :
    Reach S m (fun σ σ' X W T => ∃ A C, Fetch S.base t σ b o f v A ∧
      Store S.base S.env t σ b o f w w' σ' C W ∧ X = join A C ∧ T = []) m₂ (Y ++ Z) := by
  refine (fetch_item hi hf).seq (store_item hi ht he hs) ?_
  rintro _ σ _ σ₂ A _ C D _ _ ⟨rfl, rfl, rfl, h₃⟩ ⟨h₄, rfl⟩ _
  rw [no_join]
  exact ⟨_, _, h₃.still, h₄.still, rfl, rfl⟩

/-- Loads are silent. -/
theorem fetch_events {N : Composites} {t : Ctypes.type} {i : Item} {v : Val} {Y : Log}
    (h : fetch N t m i = some (v, Y)) : events Y = [] := by
  unfold fetch at h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := bind_inv h
    obtain ⟨_, _, h⟩ := bind_inv h
    cases h; rfl
  · split at h
    · obtain ⟨_, _, h⟩ := bind_inv h
      obtain ⟨_, _, h⟩ := bind_inv h
      obtain ⟨_, _, h⟩ := bind_inv h
      cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · contradiction

/-- A step from cells that a first computation has reached. -/
theorem merge_after {K' : Mode} {a : expr} {v : Val} {σ σ₁ : Cells} {X W : Foot} {T : Trace} (hS : Local S)
    (h : Den S j σ K' a v σ₁ X W T) : merge W σ₁ σ = σ₁ := by
  funext b o
  unfold merge
  split
  · rfl
  · exact ((h.facts hS).2 b o (by assumption)).symm

theorem unary_fine {N : Names} {op : C.unary_operator} {s t : Ctypes.type} {x y z : Side}
    {r : Option (Out Item)} (hS : Local S) (h : Fine S j m x r)
    (hx : typeof x.value = s) (ht : trUnary N op s t x = some y) (hz : y.at t = some z)
    (he : S.env = N.env) : Fine S j m z (evalUnary N.toComposites op (calm s) r) := by
  intro i m₁ Z hr
  obtain ⟨rfl, hty⟩ := Side.at_inv hz
  have value : ∀ {u}, evalUnary N.toComposites op (calm s) r = (do
        let (v, m, X) ← rvalue N.toComposites (calm s) r
        return (.value (← sem_unary_operation u v (calm s) m), m, X)) →
      Shows S j m (.right (.Eunop u x.value t)) i m₁ Z := by
    intro u he
    rw [he] at hr
    obtain ⟨⟨v, m₂, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨w, hs, hr⟩ := bind_inv hr
    cases hr
    have hR := h.value hx hv
    rw [calm_unary] at hs
    exact ⟨_, rfl, hR.map fun hM σ σ' X W T hd => .unop hd (by rw [hx]; exact unary_grow hM.pointer hs)⟩
  have step : ∀ {d} {first : Bool}, evalUnary N.toComposites op (calm s) r = (do
        let (i, m, X) ← r
        let (old, Y) ← fetch N.toComposites (calm s) m i
        let new ← stepped N.toComposites d old (calm s) m
        let (new, m, Z) ← store N.toComposites (calm s) i new m
        guard (apart (effects X) Z)
        return (.value (if first then new else old), m, X ++ Y ++ Z)) →
      ∀ l, x.place = some l → Shows S j m (.right
        (if first then .Eassignop (stepOp d) l one (incrdecr_type s) s else .Epostincr d l s)) i m₁ Z := by
    intro d first he' l hl
    rw [he'] at hr
    obtain ⟨⟨q, m₂, X⟩, hq, hr⟩ := bind_inv hr
    obtain ⟨⟨old, Y⟩, hf, hr⟩ := bind_inv hr
    obtain ⟨new, hn, hr⟩ := bind_inv hr
    obtain ⟨⟨new', m₃, Z⟩, ha, hr⟩ := bind_inv hr
    obtain ⟨_, hr⟩ := guard_inv hr
    cases hr
    obtain ⟨b, o, g, hi, htg, hR, hty⟩ := h.spot hq hl fun v hv => by subst hv; cases ha
    have hty := hty.symm.trans hx
    rw [hty] at htg
    obtain ⟨u, hu, hc⟩ := bind_inv hn
    rw [calm_incrdecr_type, calm_cast] at hc
    rw [calm_incrdecr] at hu
    refine ⟨_, rfl, (hR.seq (read_store hi htg he hf ha) ?_).assoc⟩
    rintro hM σ σ₁ σ₂ A B C D T U hd ⟨F, G, hF, hG, rfl, rfl⟩ _
    rw [List.append_nil]
    have hm := merge_after hS hd
    have hM := (Grows.of_access (store_keeps ha).1 (store_keeps ha).2).trans hM
    replace hc := cast_grow hM.pointer hc
    cases first
    · refine .step hd hty hF ?_ hc hG
      rw [he]; cases d
      · exact binary_grow hM.pointer (op := .Oadd) hu
      · exact binary_grow hM.pointer (op := .Osub) hu
    · have := Den.update (a := one) (op := stepOp d) (res := incrdecr_type s) (R := F) (Z := G)
        (U := D) (σ₃ := σ₂) (old := old) (u := u) hd hty
        (.value (.inject_int _)) ⟨fun _ _ _ h => h, fun _ _ h => h.elim, .inr rfl⟩ (by rw [hm]; exact hF)
        (by rw [he]; cases d <;> [exact binary_grow hM.pointer (op := .Oadd) hu;
          exact binary_grow hM.pointer (op := .Osub) hu]) hc (by rw [hm]; exact hG)
      rw [join_no, join_no, List.append_nil] at this
      exact this
  have dot : ∀ {l : expr} {b : Block} {o : Ptrofs} {X : Log} {f : String} {s' : Ctypes.type} {m₂ i'},
      Reach S m (fun σ σ' X W T => Den S j σ (.LV .Full) l (.Vptr b o) σ' X W T) m₂ X → typeof l = s' →
      memberTyped N.env s' (N.atom f) t = true →
      CSemantics.Objects.member N.toComposites f (calm s') b o = some i' →
      Shows S j m (.left (.Efield (.Evalof l s') (N.atom f) t)) i' m₂ X := by
    intro l b o X f s' m₂ i' hR hty hc hi
    obtain ⟨o', g, hs, ht, hd⟩ := member_den (S := S) (j := j) he hi hty hc
    cases i' with
    | value => cases hs
    | place | bits => exact ⟨_, _, _, _, rfl, hs, ht, hR.map fun _ _ _ _ _ _ h => hd h⟩
  cases op with
  | Oderef =>
    cases ht
    obtain ⟨⟨v, m₂, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨i', hi, hr⟩ := bind_inv hr
    cases hr
    cases v <;> cases hi
    exact ⟨_, _, _, _, rfl, rfl, trivial, (h.load hx hv).map fun _ _ _ _ _ _ hd => .deref hd⟩
  | Oaddrof =>
    obtain ⟨l, hl, ht⟩ := bind_inv ht
    cases ht
    obtain ⟨⟨q, m₂, X⟩, hq, hr⟩ := bind_inv hr
    cases q with
    | value | bits => contradiction
    | place b o => cases hr; exact ⟨_, rfl, (h.place hq hl).1.map fun _ _ _ _ _ _ hd => .addrof hd⟩
  | Odot f =>
    obtain ⟨hc, ht⟩ := guard_inv ht
    obtain ⟨l, hl, ht⟩ := bind_inv ht
    cases ht
    obtain ⟨⟨q, m₂, X⟩, hq, hr⟩ := bind_inv hr
    cases q with
    | value | bits => contradiction
    | place b o =>
      obtain ⟨i', hi, hr⟩ := bind_inv hr
      cases hr
      obtain ⟨hR, hty⟩ := h.place hq hl
      exact dot hR (hty.symm.trans hx) hc hi
  | Oarrow f =>
    obtain ⟨⟨v, m₂, X⟩, hv, hr⟩ := bind_inv hr
    cases v with
    | Vptr b o =>
      simp only [trUnary] at ht
      dsimp only at hr
      split at ht <;> try contradiction
      rename_i u at' hs
      obtain ⟨hc, ht⟩ := guard_inv ht
      cases ht
      rw [calm_typeconv, hs] at hr
      obtain ⟨i', hi, hr⟩ := bind_inv hr
      cases hr
      exact dot ((h.load hx hv).map fun _ _ _ _ _ _ hd => .deref (ty := u) hd) rfl hc hi
    | _ => contradiction
  | Oplus =>
    cases ht
    obtain ⟨⟨v, m₂, X⟩, hv, hr⟩ := bind_inv hr
    cases hr
    exact ⟨_, rfl, h.load hx hv⟩
  | Ominus | Olognot | Onot => cases ht; exact value rfl
  | Opreincr | Opredecr =>
    obtain ⟨l, hl, ht⟩ := bind_inv ht
    cases ht
    exact step (first := true) rfl l hl
  | Opostincr | Opostdecr =>
    obtain ⟨l, hl, ht⟩ := bind_inv ht
    cases ht
    exact step (first := false) rfl l hl

/-! ## Operators with two operands -/

/-- An operand that is evaluated later. -/
abbrev Later (S : Site) (good : Mem → Prop) (j : Val.Meminj) (y : Side)
    (r : Mem → Option (Out Item)) : Prop := ∀ m, good m → Fine S j m y (r m)

/-- The value of an operand that is evaluated later has nothing to do with new blocks. -/
def Blind (good : Mem → Prop) (N : Composites) (r : Mem → Option (Out Item)) : Prop :=
  ∀ {m m₁ m₂ X Y t v}, good m → Past m m₁ X → rvalue N t (r m₁) = some (v, m₂, Y) → apart X Y → Unseen m m₁ Y

theorem cast_bool {v : Val} {t : Ctypes.type} {b : Bool} {m : Mem} (h : bool_val v t m = some b) :
    sem_cast v t type_bool m = some (Val.of_bool b) := by
  rw [show type_bool = .Tint .IBool .Signed noattr from rfl, cast_bool_bool_val, h]

variable {s t u : Ctypes.type} {x y : Side} {r : Mem → Option (Out Item)} {N : Names}
  {v : Val} {X : Log} {i : Item}

/-- The second operand of a logical operator that the first one does not decide. -/
theorem second_fine {P : Effect} {f : expr} (hy : Later S good j y r)
    (ht : typeof y.value = t) (hP : Reach S m P m₁ X) (hg : good m₁)
    (h : evalSecond N.toComposites (calm t) X (r m₁) = some (i, m₂, Z))
    (hf : Grows m₁ S.base → ∀ σ σ₁ σ₂ A B C D w u T U, P σ σ₁ A B T → Den S j σ₁ .RV y.value w σ₂ C D U → Split S B D →
      sem_cast w (typeof y.value) type_bool S.base = some u →
      Den S j σ .RV f u σ₂ (join A C) (join B D) (T ++ U)) : Shows S j m (.right f) i m₂ Z := by
  obtain ⟨⟨w, m₃, Y⟩, hw, h⟩ := bind_inv h
  obtain ⟨c, hc, h⟩ := bind_inv h
  cases h
  have hR := (hy m₁ hg).value ht hw
  rw [calm_bool] at hc
  refine ⟨_, rfl, (hP.seq hR fun hM σ σ₁ σ₂ A B C D T U h₁ h₂ hs => ?_).settle⟩
  exact hf (hR.grows.trans hM) _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ hs
    (by rw [ht]; exact cast_bool (bool_grow hM.pointer hc))

theorem binary_fine {op : C.binary_operator} {o p : Option Ctypes.type} {z z' : Side}
    {l : Option (Out Item)} (hS : Local S) (hm : good m) (h : Fine S j m x l) (hg : Ends good l)
    (hy : Later S good j y r) (hb : Blind good N.toComposites r) (hx : typeof x.value = s) (hty : typeof y.value = t)
    (ht : trBinary op s o u x y = some z) (hz : z.at u = some z')
    (ho : ∀ w, o = some w → p = some (calm w))
    (he : S.env = N.env) : Fine S j m z' (evalBinary N.toComposites op (calm s) (calm t) p l r) := by
  intro i m' Z hr
  obtain ⟨rfl, hu⟩ := Side.at_inv hz
  have PX := fun v => Proper.den (j := j) hS .RV x.value v
  have PY := fun v => Proper.den (j := j) hS .RV y.value v
  have value : ∀ {q}, evalBinary N.toComposites op (calm s) (calm t) p l r = (do
        let (v, m, X) ← rvalue N.toComposites (calm s) l
        let (w, m, Y) ← rvalue N.toComposites (calm t) (r m)
        guard (apart X Y)
        return (.value (← sem_binary_operation N.env q v (calm s) w (calm t) m), m, X ++ Y)) →
      Shows S j m (.right (.Ebinop q x.value y.value u)) i m' Z := by
    intro q he'
    rw [he'] at hr
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    obtain ⟨hap, hr⟩ := guard_inv hr
    obtain ⟨c, hc, hr⟩ := bind_inv hr
    cases hr
    have h₁ := h.value hx hv
    have h₂ := (hy m₁ (hg.value hv)).value hty hw
    rw [calm_binary] at hc
    exact ⟨_, rfl, h₁.pair (PX v) (PY w) h₂ hap (hb hm h₁.past hw hap) fun hM σ σ₁ σ₂ A B C D T U ha hb hd =>
      .binop ha hb hd (by rw [hx, hty, he]; exact binary_grow hM.pointer hc)⟩
  have update : ∀ {q}, evalBinary N.toComposites op (calm s) (calm t) p l r = (do
        let (i, m, X) ← l
        let (v, m, Y) ← rvalue N.toComposites (calm t) (r m)
        let (old, R) ← fetch N.toComposites (calm s) m i
        guard (apart (X ++ R) Y)
        let w ← sem_cast (← sem_binary_operation N.env q old (calm s) v (calm t) m) (← p) (calm s) m
        let (w, m, Z) ← store N.toComposites (calm s) i w m
        guard (apart (effects (X ++ Y)) Z)
        return (.value w, m, X ++ R ++ Y ++ Z)) →
      ∀ l' o', x.place = some l' → o = some o' →
        Shows S j m (.right (.Eassignop q l' y.value o' s)) i m' Z := by
    intro q he' l' o' hl ho''
    rw [he'] at hr
    obtain ⟨⟨p, m₁, X⟩, hp, hr⟩ := bind_inv hr
    obtain ⟨⟨v, m₂, Y⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨⟨old, R⟩, hf, hr⟩ := bind_inv hr
    obtain ⟨hap, hr⟩ := guard_inv hr
    obtain ⟨c, hc, hr⟩ := bind_inv hr
    obtain ⟨o'', ho', hr⟩ := bind_inv hr
    obtain ⟨w, hw, hr⟩ := bind_inv hr
    obtain ⟨⟨w', m₃, Z⟩, ha, hr⟩ := bind_inv hr
    obtain ⟨_, hr⟩ := guard_inv hr
    cases hr
    cases (ho _ ho'').symm.trans ho'
    obtain ⟨b, o, g, hi, htg, h₁, hs⟩ := h.spot hp hl fun v hv => by subst hv; cases ha
    have hs := hs.symm.trans hx
    rw [hs] at htg
    have h₂ := (hy m₁ (hg _ _ _ hp)).value hty hv
    rw [calm_binary] at hc
    rw [calm_cast] at hw
    have hap : apart X Y := by
      rw [apart, List.all_append, Bool.and_eq_true] at hap
      exact hap.1
    refine ⟨_, rfl, Reach.log ((h₁.both (Proper.den hS (.LV g) l' _) (PY v) h₂ hap
      (hb hm h₁.past hv hap)).seq (read_store hi htg he hf ha) ?_) ?_ ?_ ?_⟩
    · rintro hM σ _ σ₂ _ _ C D _ _ ⟨σa, σb, A, B, A', B', T, U, ha, hb, hd, rfl, rfl, rfl, rfl⟩
        ⟨F, G, hF, hG, rfl, rfl⟩ _
      have hM := (Grows.of_access (store_keeps ‹_›).1 (store_keeps ‹_›).2).trans hM
      rw [List.append_nil]
      exact .update ha hs hb hd hF (by rw [hty, he]; exact binary_grow hM.pointer hc) (cast_grow hM.pointer hw) hG
    iterate 2
      intro c i
      simp only [Reads.append, Writes.append]
      tauto
    simp only [events_append, fetch_events hf, List.nil_append, List.append_assoc]
  cases op with
  | Oindex =>
    cases ht
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    obtain ⟨hap, hr⟩ := guard_inv hr
    obtain ⟨c, hc, hr⟩ := bind_inv hr
    obtain ⟨i', hi, hr⟩ := bind_inv hr
    cases hr
    have h₁ := h.load hx hv
    have h₂ := (hy m₁ (hg.load hv)).value hty hw
    rw [calm_binary] at hc
    cases c <;> cases hi
    exact ⟨_, _, _, _, rfl, rfl, trivial, h₁.pair (PX v) (PY w) h₂ hap (hb hm h₁.past hw hap)
      fun hM σ σ₁ σ₂ A B C D T U ha hb hd =>
        .deref (.binop ha hb hd (by rw [hx, hty, he]; exact binary_grow hM.pointer hc))⟩
  | Ocomma =>
    cases ht
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    cases hr
    have h₁ := h.load hx hv
    have h₂ := (hy m₁ (hg.load hv)).load hty hw
    exact ⟨_, rfl, (h₁.seq h₂ fun _ σ σ₁ σ₂ A B C D T U ha hb hd => .comma ha rfl hb hd).settle⟩
  | Ologand =>
    cases ht
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨c, hc, hr⟩ := bind_inv hr
    have h₁ := h.value hx hv
    rw [calm_bool] at hc
    cases c with
    | true =>
      exact second_fine hy hty h₁ (hg.value hv) hr fun hM σ σ₁ σ₂ A B C D w u T U ha hb hd hu =>
        .andTrue ha (by rw [hx]; exact bool_grow hM.pointer hc) hb hd hu
    | false =>
      cases hr
      refine ⟨_, rfl, ?_⟩
      have := (h₁.map (Q := fun σ σ' X W T => Den S j σ .RV (.Eseqand x.value y.value u) (Val.of_bool false) σ' X W T) fun hM σ σ' A B T hd => .andFalse hd (by rw [hx]; exact bool_grow hM.pointer hc))
      rw [← List.append_nil X] at this
      simpa using this.settle
  | Ologor =>
    cases ht
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨c, hc, hr⟩ := bind_inv hr
    have h₁ := h.value hx hv
    rw [calm_bool] at hc
    cases c with
    | false =>
      exact second_fine hy hty h₁ (hg.value hv) hr fun hM σ σ₁ σ₂ A B C D w u T U ha hb hd hu =>
        .orFalse ha (by rw [hx]; exact bool_grow hM.pointer hc) hb hd hu
    | true =>
      cases hr
      refine ⟨_, rfl, ?_⟩
      have := (h₁.map (Q := fun σ σ' X W T => Den S j σ .RV (.Eseqor x.value y.value u) (Val.of_bool true) σ' X W T) fun hM σ σ' A B T hd => .orTrue hd (by rw [hx]; exact bool_grow hM.pointer hc))
      rw [← List.append_nil X] at this
      simpa using this.settle
  | Oassign =>
    obtain ⟨l', hl, ht⟩ := bind_inv ht
    cases ht
    obtain ⟨⟨p, m₁, X⟩, hp, hr⟩ := bind_inv hr
    obtain ⟨⟨v, m₂, Y⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨hap, hr⟩ := guard_inv hr
    obtain ⟨w, hw, hr⟩ := bind_inv hr
    obtain ⟨⟨w', m₃, Z⟩, ha, hr⟩ := bind_inv hr
    obtain ⟨_, hr⟩ := guard_inv hr
    cases hr
    obtain ⟨b, o, g, hi, htg, h₁, hs⟩ := h.spot hp hl fun v hv => by subst hv; cases ha
    have hs := hs.symm.trans hx
    rw [hs] at htg
    have h₂ := (hy m₁ (hg _ _ _ hp)).value hty hv
    rw [htg.item hi, calm_cast] at hw
    refine ⟨_, rfl, (h₁.both (Proper.den hS (.LV g) l' _) (PY v) h₂ hap
      (hb hm h₁.past hv hap)).seq (store_item hi htg he ha) ?_⟩
    rintro hM σ _ σ₂ _ _ C D _ _ ⟨σa, σb, A, B, A', B', T, U, ha, hb, hd, rfl, rfl, rfl, rfl⟩ ⟨hG, rfl⟩ _
    rw [List.append_nil]
    have hM := (Grows.of_access (store_keeps ‹_›).1 (store_keeps ‹_›).2).trans hM
    exact .assign ha hs hb hd (by rw [hty]; exact cast_grow hM.pointer hw) hG.still
  | Oadd | Osub | Omul | Odiv | Omod | Oand | Oor | Oxor | Oshl | Oshr | Oeq | One | Olt | Ogt
  | Ole | Oge => cases ht; exact value rfl
  | _ =>
    obtain ⟨l', hl, ht⟩ := bind_inv ht
    obtain ⟨o', ho, ht⟩ := bind_inv ht
    cases ht
    exact update rfl l' o' hl ho

/-! ## Conversions, conditional expressions and calls -/

theorem converted_reach {e : Option (Out Item)} (h : Fine S j m x e)
    (hx : typeof x.value = s) (hc : converted N.toComposites (calm s) t e = some (v, m₁, X)) :
    Reach S m (fun σ σ' A B T => ∃ w, Den S j σ .RV x.value w σ' A B T ∧
      sem_cast w s t S.base = some v) m₁ X := by
  obtain ⟨⟨w, m₂, Y⟩, hv, hc⟩ := bind_inv hc
  obtain ⟨u, hu, hc⟩ := bind_inv hc
  cases hc
  have h₁ := h.operand hx hv
  rw [calm_cast_left] at hu
  exact h₁.map fun hM _ _ _ _ _ hd => ⟨w, hd, cast_grow hM.pointer hu⟩

theorem conditional_fine {q s t u : Ctypes.type} {x y z : Side} {c : Option (Out Item)}
    {a b : Mem → Option (Out Item)} (h : Fine S j m x c) (hg : Ends good c) (hy : Later S good j y a) (hz : Later S good j z b)
    (hx : typeof x.value = q) (hs : typeof y.value = s) (ht : typeof z.value = t) :
    Fine S j m (.right (.Econdition x.value y.value z.value u))
      (evalConditional N.toComposites (calm q) (calm s) (calm t) (calm u) c a b) := by
  intro i m' Z hr
  obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
  obtain ⟨f, hf, hr⟩ := bind_inv hr
  have h₁ := h.value hx hv
  rw [calm_bool] at hf
  cases f with
  | true =>
    simp only [if_true] at hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    cases hr
    have hR := converted_reach (hy m₁ (hg.value hv)) hs hw
    refine ⟨_, rfl, (h₁.seq (converted_reach (hy m₁ (hg.value hv)) hs hw) ?_).settle⟩
    rintro hM σ σ₁ σ₂ A B C D T U ha ⟨w', hb, hc⟩ hd
    replace hf := bool_grow (hR.grows.trans hM).pointer hf
    exact .cond (flag := true) ha (by rw [hx]; exact hf) hb hd (by rw [if_pos rfl, hs, ← calm_cast, calm_cast_left]; exact hc)
  | false =>
    simp only [Bool.false_eq_true, if_false] at hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    cases hr
    have hR := converted_reach (hz m₁ (hg.value hv)) ht hw
    refine ⟨_, rfl, (h₁.seq (converted_reach (hz m₁ (hg.value hv)) ht hw) ?_).settle⟩
    rintro hM σ σ₁ σ₂ A B C D T U ha ⟨w', hb, hc⟩ hd
    replace hf := bool_grow (hR.grows.trans hM).pointer hf
    exact .cond (flag := false) ha (by rw [hx]; exact hf) hb hd
      (by simp only [Bool.false_eq_true, if_false, ht]; rw [← calm_cast, calm_cast_left]; exact hc)

/-- Converted arguments. -/
def FineArgs (S : Site) (j : Val.Meminj) (m : Mem) (el : exprlist) (ts : List Ctypes.type)
    (r : Option (Out (List Val))) : Prop :=
  ∀ vs m₁ Z, r = some (vs, m₁, Z) →
    Reach S m (fun σ σ' X W T => DenArgs S j σ el ts vs σ' X W T) m₁ Z

theorem more_fine (hS : Local S) {e : Option (Out Item)}
    {el : exprlist} {ts : List Ctypes.type} {rs : Mem → Option (Out (List Val))}
    (h : Fine S j m x e) (hx : typeof x.value = s)
    (hg : Ends good e) (hs : ∀ m, good m → FineArgs S j m el ts (rs m))
    (hb : ∀ {m₁ m₂ X Y vs}, Past m m₁ X → rs m₁ = some (vs, m₂, Y) → apart X Y → Unseen m m₁ Y) :
    FineArgs S j m (.Econs x.value el) (t :: ts) (evalMore (converted N.toComposites (calm s) t e) rs) := by
  intro vs m' Z hr
  obtain ⟨⟨w, m₁, X⟩, hw, hr⟩ := bind_inv hr
  obtain ⟨⟨ws, m₂, Y⟩, hws, hr⟩ := bind_inv hr
  obtain ⟨hap, hr⟩ := guard_inv hr
  cases hr
  obtain ⟨⟨v, m₃, X'⟩, hv, hw⟩ := bind_inv hw
  obtain ⟨u, hu, hw⟩ := bind_inv hw
  cases hw
  have h₁ := h.operand hx hv
  rw [calm_cast_left] at hu
  have h₂ := hs _ (hg.operand hv) _ _ _ hws
  exact h₁.pair (Proper.den hS .RV x.value v) (Proper.args hS el ts ws) h₂ hap (hb h₁.past hws hap)
    fun hM σ σ₁ σ₂ A B C D T U ha hb hd =>
      .cons ha (by rw [hx]; exact cast_grow (h₂.grows.trans hM).pointer hu) hb hd

theorem call_fine {φ : Oracle} (hS : Local S)
    (hφ : ∀ {b t vs m v m₁ Z}, closed m vs → φ b t vs m = some (v, m₁, Z) →
      Reach S m (fun σ σ' X W T => S.call b t vs σ v σ' X W T) m₁ Z)
    {f : Option (Out Item)} {el : exprlist} {args : Mem → List Ctypes.type → Option (Out (List Val))}
    (h : Fine S j m x f) (hx : typeof x.value = t)
    (hg : Ends good f)
    (ha : ∀ {m ts vs m₁ Z}, good m → args m ts = some (vs, m₁, Z) → closed m₁ vs)
    (hs : ∀ m ts, good m → FineArgs S j m el ts (args m ts))
    (hb : ∀ {m₁ m₂ X Y ts vs}, Past m m₁ X → args m₁ ts = some (vs, m₂, Y) → apart X Y → Unseen m m₁ Y) :
    Fine S j m (.right (.Ecall x.value el u)) (evalCall N.toComposites φ (calm t) f args) := by
  intro i m' Z hr
  obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
  cases v with
  | Vptr b o =>
    obtain ⟨ho, hr⟩ := guard_inv hr
    cases eq_of_beq ho
    dsimp only at hr
    split at hr <;> try contradiction
    rename_i ts r cc hc
    rw [calm_fun] at hc
    obtain ⟨_, hr⟩ := guard_inv hr
    obtain ⟨⟨vs, m₂, Y⟩, hvs, hr⟩ := bind_inv hr
    obtain ⟨hap, hr⟩ := guard_inv hr
    obtain ⟨⟨w, m₃, Z⟩, hw, hr⟩ := bind_inv hr
    cases hr
    have h₁ := h.load hx hv
    have h₂ := hs _ _ (hg.load hv) _ _ _ hvs
    refine ⟨_, rfl, ((h₁.both (Proper.den hS .RV _ _) (Proper.args hS _ _ _) h₂ hap
      (hb h₁.past hvs hap)).seq (hφ (ha (hg.load hv) hvs) hw) ?_).settle⟩
    rintro _ σ _ σ₂ _ _ C D _ _ ⟨σa, σb, A, B, A', B', T, U, ha, hb, hd, rfl, rfl, rfl, rfl⟩ hG hd'
    exact .call ha (by rw [hx]; exact hc) hb hd hG hd'
  | _ => contradiction

/-- An exact call has no promoted arguments. -/
theorem further_none {t : Ctypes.type} {as : List C.exp} {us : List Ctypes.type}
    (h : exact t as.length = true) (hu : Γ.further t as = some us) : us = [] := by
  unfold exact at h
  unfold Ctx.further at hu
  split at h
  · rename_i ts r cc hc
    rw [hc] at hu
    dsimp only at hu
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq (eq_of_beq h))] at hu
    split at hu <;> cases hu <;> rfl
  · contradiction

theorem mapM_eq {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x) :
    ∀ l : List α, l.mapM f = l.mapM g
  | [] => rfl
  | x :: l => by simp only [List.mapM_cons, h x, mapM_eq h l]

/-- The types that the typed evaluation gives to all arguments. -/
theorem argTypes_further {ts us more : List Ctypes.type} {r : Ctypes.type} {cc : CallingConvention}
    {as : List C.exp} (hN : K.names = Γ.names) (h : argTypes K.names (.Tfunction ts r cc) as = some us)
    (hm : Γ.further (.Tfunction ts r cc) as = some more) : us = ts ++ more := by
  unfold argTypes at h
  unfold Ctx.further at hm
  dsimp only [classify_fun] at h hm
  split at h
  · rename_i hv
    rw [if_pos hv] at hm
    obtain ⟨ws, hw, h⟩ := bind_inv h
    cases h
    rw [hN] at hw
    have : ws = more := Option.some.inj (hw.symm.trans hm)
    rw [this]
  · contradiction

/-- A call with arguments beyond the parameters. The import for these
    types does what the declared function does. -/
theorem wide_fine (T : Serves S K Γ good closed) (hm : good m) {id : C.ident}
    {ty : C.typ} {ts us more : List Ctypes.type} {r u ut : Ctypes.type} {cc : CallingConvention} {a : Ident}
    {el : exprlist} {as : List C.exp} (hv : K.variant id us = some (a, u)) (hus : us = ts ++ more)
    (hs : ∀ m ts, good m → FineArgs S j m el ts (evalArgs Γ m as ts)) :
    Fine S j m (.right (.Ecall (.Evalof (.Evar a u) u) el ut))
      (evalCall Γ.names.toComposites Γ.call (.Tfunction ts r cc) (eval Γ m (.mk (.EVar id) ty))
        fun m ts => evalArgs Γ m as (ts ++ more)) := by
  intro i m' Z hr
  obtain ⟨⟨v, m₁, X⟩, hv', hr⟩ := bind_inv hr
  obtain ⟨⟨i, m₂, X'⟩, hi, hv'⟩ := bind_inv hv'
  rw [eval] at hi
  obtain ⟨b, hb, hi⟩ := bind_inv hi
  cases hi
  obtain ⟨⟨w, Y'⟩, hf, hv'⟩ := bind_inv hv'
  cases hv'
  cases hf
  obtain ⟨_, hr⟩ := guard_inv hr
  dsimp only [classify_fun] at hr
  obtain ⟨⟨vs, m₂, Y⟩, hvs, hr⟩ := bind_inv hr
  obtain ⟨hap, hr⟩ := guard_inv hr
  obtain ⟨⟨w, m₃, Z⟩, hw, hr⟩ := bind_inv hr
  cases hr
  obtain ⟨b', r', cc', hfind, rfl, hw'⟩ := T.variant hv hb hw
  rw [← hus] at hvs
  have h₁ : Reach S m (fun σ σ' X W T => Den S j σ .RV
      (.Evalof (.Evar a (.Tfunction us r' cc')) (.Tfunction us r' cc')) (.Vptr b' POfs.zero) σ' X W T) m [] :=
    .idle fun σ => by
      have := Den.fetch (S := S) (j := j) (σ := σ) (.name hfind) rfl (.reference rfl)
      rwa [join_no] at this
  have h₂ := hs _ _ hm _ _ _ hvs
  refine ⟨_, rfl, ((h₁.both (Proper.den T.local_ .RV _ _) (Proper.args T.local_ _ _ _) h₂ hap
    (T.unseenArgs hm h₁.past hvs hap)).seq (T.call (T.args hm hvs).2 hw') ?_).settle⟩
  rintro _ σ _ σ₂ _ _ C D _ _ ⟨σa, σb, A, B, A', B', T, U, ha, hb, hd, rfl, rfl, rfl, rfl⟩ hG hd'
  exact .call ha rfl hb hd hG hd'

/-- The operator converts its operand. -/
theorem absolute_cast {t : Ctypes.type} {v w : Val} {m : Mem} (ht : absolutes t = true)
    (h : sem_cast v t (.Tfloat .F64 noattr) m = some w) :
    ∃ x, w = .Vfloat x ∧ sem_unary_operation .Oabsfloat v t m = some (.Vfloat x.abs) := by
  cases t <;> try contradiction
  case Tint sz sg a => cases sz <;> cases sg <;> cases ht <;> cases v <;> cases h <;> exact ⟨_, rfl, rfl⟩
  case Tlong sg a => cases sg <;> cases v <;> cases h <;> exact ⟨_, rfl, rfl⟩
  case Tfloat sz a => cases sz <;> cases v <;> cases h <;> exact ⟨_, rfl, rfl⟩

/-- A call of `__builtin_fabs` is an operator. -/
theorem absolute_fine (T : Serves S K Γ good closed) (hm : good m) {f : C.exp}
    (hf : K.absolute f = true) {el : exprlist} {g : expr} {s : Ctypes.type} (hg : trAbsolute el = some g)
    (hs : Γ.type f = some s) {us : List Ctypes.type} {args : Mem → List Ctypes.type → Option (Out (List Val))}
    (ha : ∀ m ts, good m → FineArgs S j m el (ts ++ us) (args m ts)) :
    Fine S j m (.right g) (evalCall Γ.names.toComposites Γ.call s (eval Γ m f) args) := by
  obtain ⟨id, ty, rfl, ⟨ts, r, cc, ht⟩, back⟩ := T.absolute hf
  cases ht.symm.trans hs
  intro i m' Z hr
  obtain ⟨⟨v, m₁, X⟩, hv', hr⟩ := bind_inv hr
  obtain ⟨⟨i, m₂, X'⟩, hi, hv'⟩ := bind_inv hv'
  rw [eval] at hi
  obtain ⟨b, hb, hi⟩ := bind_inv hi
  cases hi
  obtain ⟨⟨w, Y'⟩, hf, hv'⟩ := bind_inv hv'
  cases hv'
  cases hf
  obtain ⟨_, hr⟩ := guard_inv hr
  dsimp only [classify_fun] at hr
  obtain ⟨⟨vs, m₂, Y⟩, hvs, hr⟩ := bind_inv hr
  obtain ⟨hap, hr⟩ := guard_inv hr
  obtain ⟨⟨w, m₃, Z⟩, hw, hr⟩ := bind_inv hr
  cases hr
  obtain ⟨⟨_, ht⟩, hv, rfl, hZ⟩ := back hb hw
  cases ht
  unfold trAbsolute at hg
  split at hg <;> try contradiction
  split at hg <;> try contradiction
  rename_i a hta
  cases hg
  refine ⟨_, rfl, ((ha _ _ hm _ _ _ hvs).map ?_).log ?_ ?_ ?_⟩
  · intro _ σ σ' A B T hd
    cases hd with
    | cons hd hc hn _ =>
      cases hn
      rw [join_no, join_no, List.append_nil, merge_after T.local_ hd]
      obtain ⟨x, rfl, hx⟩ := absolute_cast hta hc
      cases hv x rfl
      exact .unop hd hx
  · intro b o h
    simp only [List.nil_append, Reads.append, Reads.settle]
    exact .inl h
  · intro b o h
    simp only [List.nil_append, Writes.append, Writes.settle]
    exact .inl h
  · simp only [List.nil_append, events_append, events_settle, hZ, List.append_nil]

/-! ## Expressions -/

mutual
/-- The converted expression has the effect of the typed evaluation. -/
theorem tr_fine (T : Serves S K Γ good closed) : ∀ (e : C.exp) (x : Side), tr K e = some x →
    Later S good j x (eval Γ · e)
  | .mk d ty, x, hx => by
    intro m hm
    have hT := T.names
    cases d with
    | EConst c =>
      rw [tr] at hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      cases c with
      | CInt n k _ =>
        rw [eval] at hr
        cases hx; cases hr
        exact ⟨_, rfl, .idle fun σ => .value (by unfold Cparser.CSemantics.Scalars.literal; split <;> constructor)⟩
      | CEnum _ n =>
        rw [eval] at hr
        cases hx; cases hr
        exact ⟨_, rfl, .idle fun σ => .value (by unfold Cparser.CSemantics.Scalars.literal; split <;> constructor)⟩
      | CFloat f k =>
        rw [eval] at hr
        obtain ⟨v, hv, hx⟩ := bind_inv hx
        obtain ⟨v', hv', hr⟩ := bind_inv hr
        cases hv.symm.trans hv'
        cases hx; cases hr
        exact ⟨_, rfl, .idle fun σ => .value (by
          unfold real at hv
          dsimp only at hv
          split at hv <;> first | contradiction | (obtain ⟨_, hv⟩ := guard_inv hv; cases hv; constructor))⟩
      | CStr | CWStr =>
        rw [eval] at hr <;> try (intros; contradiction)
        obtain ⟨a, ha, hx⟩ := bind_inv hx
        obtain ⟨b, hb, hr⟩ := bind_inv hr
        cases hx; cases hr
        exact ⟨_, _, _, _, rfl, rfl, trivial, .idle fun σ => .name (T.literal ha hb)⟩
    | ESizeof u =>
      rw [tr] at hx
      obtain ⟨a, ha, hx⟩ := bind_inv hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨a', ha', hr⟩ := bind_inv hr
      rw [← hT, Names.ctype_iff ha] at ha'
      cases ha'; cases hx; cases hr
      refine ⟨_, rfl, .idle fun σ => ?_⟩
      rw [Composites.size, ← T.env, calm_sizeof]
      exact .sizeof
    | EAlignof u =>
      rw [tr] at hx
      obtain ⟨a, ha, hx⟩ := bind_inv hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨a', ha', hr⟩ := bind_inv hr
      rw [← hT, Names.ctype_iff ha] at ha'
      cases ha'; cases hx; cases hr
      refine ⟨_, rfl, .idle fun σ => ?_⟩
      rw [← T.env, calm_alignof]
      exact .alignof
    | EVar id =>
      rw [tr] at hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      obtain ⟨a, ha, hx⟩ := bind_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨b, hb, hr⟩ := bind_inv hr
      cases hx; cases hr
      exact ⟨_, _, _, _, rfl, rfl, trivial, .idle fun σ => .name (T.name ha hb)⟩
    | EUnop op a =>
      rw [tr] at hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      obtain ⟨s, hs, hx⟩ := bind_inv hx
      obtain ⟨y, hy, hx⟩ := bind_inv hx
      obtain ⟨z, hz, hx⟩ := bind_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨s', hs', hr⟩ := bind_inv hr
      rw [Ctx.type, ← hT, Names.ctype_iff hs] at hs'
      cases hs'
      rw [hT] at hz
      exact unary_fine T.local_ (tr_fine T a y hy m hm)
        (Option.some.inj ((tr_type hy).symm.trans hs)) hz hx T.env _ _ _ hr
    | EBinop op a b u =>
      rw [tr] at hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      obtain ⟨s, hs, hx⟩ := bind_inv hx
      obtain ⟨y, hy, hx⟩ := bind_inv hx
      obtain ⟨y', hy', hx⟩ := bind_inv hx
      obtain ⟨z, hz, hx⟩ := bind_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨s', hs', hr⟩ := bind_inv hr
      obtain ⟨q, hq, hr⟩ := bind_inv hr
      rw [Ctx.type, ← hT, Names.ctype_iff hs] at hs'
      cases hs'
      rw [Ctx.type, ← hT, tr_calm hy'] at hq
      cases hq
      exact binary_fine T.local_ hm (tr_fine T a y hy m hm) (fun _ _ _ h => T.eval hm h) (tr_fine T b y' hy') T.unseen
        (Option.some.inj ((tr_type hy).symm.trans hs)) rfl
        hz hx (fun w hw => by rw [← hT]; exact Names.ctype_iff hw) T.env _ _ _ hr
    | EConditional c a b =>
      rw [tr] at hx
      obtain ⟨y, hy, hx⟩ := bind_inv hx
      obtain ⟨y₁, hy₁, hx⟩ := bind_inv hx
      obtain ⟨y₂, hy₂, hx⟩ := bind_inv hx
      obtain ⟨t, ht, hx⟩ := bind_inv hx
      cases hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨q, hq, hr⟩ := bind_inv hr
      obtain ⟨s₁, hs₁, hr⟩ := bind_inv hr
      obtain ⟨s₂, hs₂, hr⟩ := bind_inv hr
      obtain ⟨t', ht', hr⟩ := bind_inv hr
      rw [← hT, Names.ctype_iff ht] at ht'
      cases ht'
      rw [Ctx.type, ← hT] at hq hs₁ hs₂
      cases (tr_calm hy).symm.trans hq
      cases (tr_calm hy₁).symm.trans hs₁
      cases (tr_calm hy₂).symm.trans hs₂
      exact conditional_fine (tr_fine T c y hy m hm) (fun _ _ _ h => T.eval hm h) (tr_fine T a y₁ hy₁) (tr_fine T b y₂ hy₂)
        rfl rfl rfl _ _ _ hr
    | ECast u a =>
      rw [tr] at hx
      obtain ⟨y, hy, hx⟩ := bind_inv hx
      obtain ⟨q, hq, hx⟩ := bind_inv hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      obtain ⟨rfl, _⟩ := Side.at_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨s, hs, hr⟩ := bind_inv hr
      obtain ⟨q', hq', hr⟩ := bind_inv hr
      obtain ⟨⟨v, m₂, X⟩, hv, hr⟩ := bind_inv hr
      cases hr
      rw [← hT, Names.ctype_iff hq] at hq'
      cases hq'
      rw [Ctx.type, ← hT] at hs
      cases (tr_calm hy).symm.trans hs
      refine ⟨_, rfl, (converted_reach (tr_fine T a y hy m hm) rfl hv).map ?_⟩
      rintro _ σ σ' A B T ⟨w, hd, hc⟩
      exact .cast hd (by rwa [← calm_cast_left, calm_cast] at hc)
    | ECall f args =>
      rw [tr] at hx
      obtain ⟨el, hel, hx⟩ := bind_inv hx
      obtain ⟨t, _, hx⟩ := bind_inv hx
      intro i m₁ Z hr
      beta_reduce at hr
      rw [eval] at hr
      obtain ⟨s, hs, hr⟩ := bind_inv hr
      obtain ⟨us, hus, hr⟩ := bind_inv hr
      split at hx
      · rename_i habs
        obtain ⟨g, hg, hx⟩ := bind_inv hx
        obtain ⟨rfl, _⟩ := Side.at_inv hx
        exact absolute_fine T hm habs hg hs (fun m ts hm => tr_args T args el hel m _ hm) _ _ _ hr
      obtain ⟨y, hy, hx⟩ := bind_inv hx
      obtain ⟨g, hg, hx⟩ := bind_inv hx
      cases hx
      rw [Ctx.type, ← hT] at hs
      cases (tr_calm hy).symm.trans hs
      unfold trCallee at hg
      split at hg
      case isFalse =>
        split at hg <;> try contradiction
        rename_i id fty
        obtain ⟨ws, hws, hg⟩ := bind_inv hg
        obtain ⟨⟨a, u⟩, ha, hg⟩ := bind_inv hg
        cases hg
        cases hs' : typeof y.value <;> rw [hs'] at hws hus hr <;> try contradiction
        exact wide_fine T hm ha (argTypes_further hT hws hus)
          (fun m ts hm => tr_args T args el hel m ts hm) _ _ _ hr
      rename_i hexact
      cases hg
      obtain rfl := further_none hexact (by rwa [Ctx.further, calm_fun] at hus)
      simp only [List.append_nil] at hr
      exact call_fine T.local_ T.call (tr_fine T f y hy m hm)
        rfl (fun _ _ _ h => T.eval hm h)
        (fun hm h => (T.args hm h).2) (fun m ts hm => tr_args T args el hel m ts hm)
        (T.unseenArgs hm) _ _ _ hr
    | ECompound => rw [tr] at hx; contradiction

theorem tr_args (T : Serves S K Γ good closed) : ∀ (as : List C.exp) (el : exprlist), trArgs K as = some el →
    ∀ m ts, good m → FineArgs S j m el ts (evalArgs Γ m as ts)
  | [], el, hx, m, ts, _ => by
    rw [trArgs] at hx
    cases hx
    intro vs m₁ Z hr
    cases ts with
    | nil => rw [evalArgs] at hr; cases hr; exact .idle fun σ => .nil
    | cons => simp [evalArgs] at hr
  | a :: as, el, hx, m, ts, hm => by
    rw [trArgs] at hx
    obtain ⟨y, hy, hx⟩ := bind_inv hx
    obtain ⟨el', hel, hx⟩ := bind_inv hx
    cases hx
    intro vs m₁ Z hr
    cases ts with
    | nil => simp [evalArgs] at hr
    | cons t ts =>
      rw [evalArgs] at hr
      obtain ⟨s, hs, hr⟩ := bind_inv hr
      rw [Ctx.type, ← T.names] at hs
      cases (tr_calm hy).symm.trans hs
      exact more_fine T.local_ (tr_fine T a y hy m hm)
        rfl (fun _ _ _ h => T.eval hm h)
        (fun m hm => tr_args T as el' hel m ts hm) (T.unseenArgs hm)
        _ _ _ hr
end

end LCC.Cfrontend.C2CProof.Objects
