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
    Reach S m (fun σ σ' X W R T => S.call b t vs σ v σ' X W R T) m₁ Z
  /-- A computation without a conflict does not know the blocks that were created before it. -/
  unseen : ∀ {m m₁ m₂ X Y t e v}, good m → Past m m₁ X → Shifts m m₁ X → rvalue Γ.names.toComposites t (CSemantics.Objects.eval Γ m₁ e) = some (v, m₂, Y) →
    apart X Y → Unseen m m₁ Y
  unseenArgs : ∀ {m m₁ m₂ X Y es ts vs}, good m → Past m m₁ X → Shifts m m₁ X → evalArgs Γ m₁ es ts = some (vs, m₂, Y) →
    apart X Y → Unseen m m₁ Y
  variant : ∀ {id : C.ident} {us a u t b vs m v m₁ Z}, K.variant id us = some (a, u) →
    Γ.find id.stamp = some b → Γ.call b t vs m = some (v, m₁, Z) →
    ∃ b' r cc, S.find a u b' ∧ u = .Tfunction us r cc ∧ Γ.call b' u vs m = some (v, m₁, Z)
  absolute : ∀ {f : C.exp}, K.absolute f = true → ∃ id ty, f = .mk (.EVar id) ty ∧
    (∃ ts r cc, Γ.names.type ty = some (.Tfunction ts r cc)) ∧
    ∀ {b t vs m v m₁ Z}, Γ.find id.stamp = some b → Γ.call b t vs m = some (v, m₁, Z) →
      (∃ cc, t = .Tfunction [.Tfloat .F64 noattr] (.Tfloat .F64 noattr) cc) ∧
      (v = .Vundef ∨ ∃ x, vs = [.Vfloat x] ∧ v = .Vfloat x.abs) ∧ m₁ = m ∧ events Z = []

variable {S : Site} {good : Mem → Prop} {closed : Mem → List Val → Prop} {j : Val.Meminj} {K : Scope} {Γ : Ctx} {m m₁ : Mem} {Z : Log}

/-! ## Operators at the end of a computation or before it -/

section
variable {m' : Mem} {σ : Cells} {L : Foot} {X Y : Log} {v w u : Val} {s t : Ctypes.type}

/-- An operator in the memory `m`, whose blocks still have numbers at the end. -/
theorem Like.tells (h : Like m σ) (hv : ∀ b, valid_block m b → valid_block m₁ b)
    (hr : ∀ b o, Reads X b o → Reads Z b o) : Tells m X σ (Asked m₁ Z) :=
  ⟨fun b hb hR => ⟨⟨hv b hb, hr _ _ hR⟩, h b _ hb⟩⟩

theorem Like.told (h : Like m σ) : Tells m Z σ (Asked m Z) := h.tells (fun _ => id) fun _ _ => id

/-- An operator in the memory `m` before a computation without a conflict. -/
theorem Like.before (h : Like m₁ σ) (hp : Past m m₁ Y) (ha : apart X Y)
    (hr : ∀ b o, Reads X b o → Reads Z b o) : Tells m X σ (Asked m₁ Z) :=
  ⟨fun b hb hR => ⟨⟨hp.valid hb, hr _ _ hR⟩, (h b _ (hp.valid hb)).trans
    (hp.same b _ hb ((apart_bytes ha).2 hR))⟩⟩

theorem Tells.test (h : Tells m Z σ L) (hv : Looked (calm t) v Z) {c : Bool}
    (hs : bool_val v (calm t) m = some c) : Truth σ L v t c := fun k hi => by
  have := h.truth hv hs k hi
  rwa [calm_bool] at this

theorem Tells.unop (h : Tells m Z σ L) (hv : Looked (calm t) v Z) {op : unary_operation}
    (hs : sem_unary_operation op v (calm t) m = some w) : Unary σ L op v t w := fun k hi => by
  have := h.unary hv hs k hi
  rwa [calm_unary] at this

theorem Tells.binop (h : Tells m Z σ L) (hv : Looked (calm s) v Z) (hw : Looked (calm t) w Z)
    {ce : composite_env} {op : binary_operation}
    (hs : sem_binary_operation ce op v (calm s) w (calm t) m = some u) : Binary σ L ce op v s w t u := fun k hi hj => by
  have := h.binary (fun M hM => binary_looked hv hw hM) hs k hi hj
  rwa [calm_binary] at this

theorem Tells.free (h : Tells m Z σ L) {ce : composite_env} {op : binary_operation}
    (hf : ∀ M, sem_binary_operation ce op v (calm s) w (calm t) M = sem_binary_operation ce op v (calm s) w (calm t) m)
    (hs : sem_binary_operation ce op v (calm s) w (calm t) m = some u) : Binary σ L ce op v s w t u := fun k hi hj => by
  have := h.binary (fun M _ => hf M) hs k hi hj
  rwa [calm_binary] at this

/-- One more or one less does not look at the memory. -/
theorem Tells.stepped (h : Tells m Z σ L) {N : Composites} {d : incr_or_decr}
    (hs : stepped N d v (calm t) m = some w) : ∃ u,
      Binary σ L N.env (match d with | .Incr => .Oadd | .Decr => .Osub) v t (.Vint I32.one) type_int32s u ∧
      Casts σ L u (incrdecr_type t) t w := by
  obtain ⟨u, hu, hc⟩ := Option.bind_eq_some_iff.mp hs
  refine ⟨u, ?_, ?_⟩
  · cases d
    · exact h.free (t := type_int32s) (op := .Oadd) (fun M => add_free ..) hu
    · exact h.free (t := type_int32s) (op := .Osub) (fun M => sub_free ..) hu
  · refine h.casts (fun M _ => ?_) (by rwa [calm_incrdecr_type, calm_cast] at hc)
    cases hb : isBool t with
    | false => exact cast_free hb ..
    | true =>
      unfold isBool at hb
      split at hb
      · cases u <;> rfl
      · cases hb

end

/-- The converted expression denotes the item of the typed semantics. -/
def Shows (S : Site) (j : Val.Meminj) (m : Mem) (x : Side) (i : Item) (m₁ : Mem) (Z : Log) : Prop :=
  match i with
  | .value v => ∃ r, x = .right r ∧ Reach S m (fun σ σ' X W R T => Den S j σ .RV r v σ' X W R T) m₁ Z
  | i => ∃ l b o f, x = .left l ∧ spot i = some (b, o, f) ∧ Typed (calm (typeof l)) f ∧
      Reach S m (fun σ σ' X W R T => Den S j σ (.LV f) l (.Vptr b o) σ' X W R T) m₁ Z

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

theorem also_idle (R : Slots) : also R idle = R := funext fun _ => propext ⟨fun h => h.elim id False.elim, .inl⟩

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
    (hl : CSemantics.Objects.look t v = some Z) : Reach S m P m₁ (Y ++ Z) :=
  h.log (fun _ _ h => Reads.append.mpr (.inl h)) (fun _ _ h => Sets.append.mpr (.inl h))
    (fun _ _ h => Writes.append.mpr (.inl h))
    (by rw [events_append, events_look hl, List.append_nil]) fun _ h => Upd.append.mpr (.inl h)

theorem Fine.load {N : Composites} {x : Side} {r : Option (Out Item)} {t : Ctypes.type} {v : Val}
    (h : Fine S j m x r) (ht : typeof x.value = t) (hr : load N (calm t) r = some (v, m₁, Z)) :
    Reach S m (fun σ σ' X W R T => Den S j σ .RV x.value v σ' X W R T) m₁ Z := by
  obtain ⟨⟨i, m₂, X⟩, hi, hr⟩ := bind_inv hr
  obtain ⟨⟨w, Y⟩, hf, hr⟩ := bind_inv hr
  cases hr
  have hs := h _ _ _ hi
  have place : (∃ l b o f, x = .left l ∧ spot i = some (b, o, f) ∧ Typed (calm (typeof l)) f ∧
      Reach S m (fun σ σ' X W R T => Den S j σ (.LV f) l (.Vptr b o) σ' X W R T) m₁ X) →
      Reach S m (fun σ σ' X W R T => Den S j σ .RV x.value v σ' X W R T) m₁ (X ++ Y) := by
    rintro ⟨l, b, o, f, rfl, hi, _, hl⟩
    refine hl.seq (fetch_item hi hf) fun _ σ σ₁ σ₂ A B C D R₁ R₂ T U h₁ ⟨h₂, h₃, h₆, h₅, h₄⟩ _ => ?_
    subst h₂ h₃ h₅ h₆
    rw [join_no, also_idle, List.append_nil]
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
    Reach S m (fun σ σ' X W R T => Den S j σ .RV x.value v σ' X W R T) m₁ Z := by
  obtain ⟨_, _, hv, hl, rfl⟩ := rvalue_iff.mp hr
  exact (h.load ht hv).look hl

theorem Fine.operand {N : Composites} {x : Side} {r : Option (Out Item)} {s t : Ctypes.type} {v : Val}
    (h : Fine S j m x r) (ht : typeof x.value = s) (hr : operand N (calm s) t r = some (v, m₁, Z)) :
    Reach S m (fun σ σ' X W R T => Den S j σ .RV x.value v σ' X W R T) m₁ Z := by
  unfold CSemantics.Objects.operand at hr
  split at hr
  · exact h.value ht hr
  · exact h.load ht hr

/-- An operand that denotes an object or bit-field. -/
theorem Fine.spot {x : Side} {r : Option (Out Item)} {i : Item} {l : expr}
    (h : Fine S j m x r) (hr : r = some (i, m₁, Z)) (hl : x.place = some l) (hv : ∀ v, i ≠ .value v) :
    ∃ b o f, spot i = some (b, o, f) ∧ Typed (calm (typeof l)) f ∧
      Reach S m (fun σ σ' X W R T => Den S j σ (.LV f) l (.Vptr b o) σ' X W R T) m₁ Z ∧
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
    Reach S m (fun σ σ' X W R T => Den S j σ (.LV .Full) l (.Vptr b o) σ' X W R T) m₁ Z ∧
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

/-- A member of the structure that `a` gives the address of. -/
theorem member_den {N : Composites} {f : String} {s t : Ctypes.type} {b : Block} {o : Ptrofs} {i : Item}
    {a : expr} (he : S.env = N.env) (hm : CSemantics.Objects.member N f (calm s) b o = some i)
    (ha : typeof a = s) (hc : memberTyped N.env s (N.atom f) t = true) :
    ∃ o' g, spot i = some (b, o', g) ∧ Typed (calm t) g ∧ ∀ {σ σ' : Cells} {X W : Foot} {R : Slots} {T : Trace},
      Den S j σ .RV a (.Vptr b o) σ' X W R T →
      Den S j σ (.LV g) (.Efield a (N.atom f) t) (.Vptr b o') σ' X W R T := by
  obtain ⟨d, g, hi, ⟨id, a, co, hs, h₁, h₂⟩ | ⟨id, a, co, hs, h₁, h₂⟩⟩ := member_inv hm <;>
    cases s <;> cases hs
  · refine ⟨_, g, hi, ?_, fun h => .struct (at' := _) h ha (by rw [he]; exact h₁) (by rw [he]; exact h₂)⟩
    cases g with
    | Full => trivial
    | Bits => simpa [memberTyped, h₁, h₂, Typed] using hc
  · refine ⟨_, g, hi, ?_, fun h => .union (at' := _) h ha (by rw [he]; exact h₁) (by rw [he]; exact h₂)⟩
    cases g with
    | Full => trivial
    | Bits => simpa [memberTyped, h₁, h₂, Typed] using hc

/-- Only structures and unions have members. -/
theorem member_copy {N : Composites} {f : String} {s : Ctypes.type} {b : Block} {o : Ptrofs} {i : Item}
    (hm : CSemantics.Objects.member N f (calm s) b o = some i) :
    access_mode s = .By_copy ∧ access_mode (calm s) = .By_copy := by
  obtain ⟨d, g, hi, ⟨id, a, co, hs, h₁, h₂⟩ | ⟨id, a, co, hs, h₁, h₂⟩⟩ := member_inv hm <;>
    cases s <;> cases hs <;> exact ⟨rfl, rfl⟩

/-- The value of a structure is its address. -/
theorem Den.copy {l : expr} {s : Ctypes.type} {v : Val} {σ σ' : Cells} {X W : Foot} {R : Slots} {T : Trace}
    (h : Den S j σ (.LV .Full) l v σ' X W R T) (hl : typeof l = s) (hs : access_mode s = .By_copy) :
    Den S j σ .RV (.Evalof l s) v σ' X W R T := by
  have hv : ∃ b o, v = .Vptr b o := by cases h <;> exact ⟨_, _, rfl⟩
  obtain ⟨b, o, rfl⟩ := hv
  have := Den.fetch h hl (.copy hs)
  rwa [join_no] at this

theorem Reach.assoc {P : Effect} {X Y Z : Log} (h : Reach S m P m₁ (X ++ (Y ++ Z))) :
    Reach S m P m₁ (X ++ Y ++ Z) := by rwa [List.append_assoc]

/-- Reading an object and storing something in it. -/
theorem read_store {N : Composites} {t : Ctypes.type} {i : Item} {b : Block} {o : Ptrofs} {f : bitfield}
    {v w w' : Val} {m₂ : Mem} {Y : Log} (hi : spot i = some (b, o, f)) (ht : Typed (calm t) f)
    (he : S.env = N.env)
    (hf : fetch N (calm t) m i = some (v, Y)) (hs : store N (calm t) i w m = some (w', m₂, Z)) :
    Reach S m (fun σ σ' X W R T => ∃ A C, Fetch t σ b o f v A ∧
      Store S.env t σ b o f w w' σ' C W ∧ X = join A C ∧ R = idle ∧ T = []) m₂ (Y ++ Z) := by
  refine (fetch_item hi hf).seq (store_item hi ht he hs) ?_
  rintro _ σ _ σ₂ A _ C D _ _ _ _ ⟨rfl, rfl, rfl, rfl, h₃⟩ ⟨h₄, rfl, rfl⟩ _
  rw [no_join, also_idle]
  exact ⟨_, _, h₃.still, h₄.still, rfl, rfl, rfl⟩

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
theorem merge_after {K' : Mode} {a : expr} {v : Val} {σ σ₁ : Cells} {X W : Foot} {R : Slots} {T : Trace}
    (hS : Local S) (h : Den S j σ K' a v σ₁ X W R T) : merge W σ₁ σ = σ₁ := by
  funext b o
  unfold merge
  split
  · rfl
  · exact ((h.facts hS).frame b o (by assumption)).symm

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
    exact ⟨_, rfl, hR.ask fun σ σ' X W R T hl hd =>
      .unop hd (by rw [hx]; exact hl.told.unop (rvalue_looked hv) hs)⟩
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
    refine ⟨_, rfl, (hR.seq (read_store hi htg he hf ha) ?_).assoc⟩
    rintro σ σ₁ σ₂ A B C D R₁ R₂ T U hl hd ⟨F, G, hF, hG, rfl, rfl, rfl⟩ _
    rw [List.append_nil, also_idle]
    have hm := merge_after hS hd
    obtain ⟨u, hu, hc⟩ := (Tells.stepped (σ := σ₁) (L := no) (Z := [])
      ⟨fun _ _ h => absurd h CSemantics.Objects.Reads.nil⟩ hn)
    rw [← he] at hu
    cases first
    · have := Den.step (d := d) hd hty hF hu hc hG
      rwa [join_no] at this
    · have := Den.update (a := one) (op := stepOp d) (res := incrdecr_type s) (P := F) (Z := G)
        (U := D) (σ₃ := σ₁) (σ₄ := σ₂) (old := old) (u := u) (L := no) hd hty
        (.value (.inject_int _)) (Apart.plain (fun _ _ _ h => h) (fun _ _ h => h.elim) (.inr rfl))
        (by have := Joins.plainly σ σ₁ σ B R₁; rwa [hm] at this) hF
        (by cases d <;> exact hu) hc hG
      rw [join_no, join_no, join_no, also_idle, List.append_nil] at this
      exact this
  have dot : ∀ {l : expr} {b : Block} {o : Ptrofs} {X : Log} {f : String} {s' : Ctypes.type} {m₂ i'},
      Reach S m (fun σ σ' X W R T => Den S j σ .RV l (.Vptr b o) σ' X W R T) m₂ X → typeof l = s' →
      memberTyped N.env s' (N.atom f) t = true →
      CSemantics.Objects.member N.toComposites f (calm s') b o = some i' →
      Shows S j m (.left (.Efield l (N.atom f) t)) i' m₂ X := by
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
    cases ht
    obtain ⟨⟨q, m₂, X⟩, hq, hr⟩ := bind_inv hr
    obtain ⟨⟨b, o⟩, hb, hr⟩ := bind_inv hr
    obtain ⟨i', hi, hr⟩ := bind_inv hr
    cases hr
    refine dot ?_ hx hc hi
    cases q with
    | bits => cases hb
    | value v =>
      cases v <;> cases hb
      exact h.load (N := N.toComposites) hx (by simp [load, hq, fetch])
    | place =>
      cases hb
      obtain ⟨l, _, _, _, rfl, hs, _, hR⟩ := h _ _ _ hq
      cases hs
      exact hR.map fun _ _ _ _ _ _ hd => hd.copy rfl (by rw [show typeof l = s from hx]; exact (member_copy hi).1)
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
      exact dot ((h.load hx hv).map fun _ _ _ _ _ _ hd => (Den.deref (ty := u) hd).copy rfl (member_copy hi).1) rfl hc hi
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
  ∀ {m m₁ m₂ X Y t v}, good m → Past m m₁ X → Shifts m m₁ X → rvalue N t (r m₁) = some (v, m₂, Y) → apart X Y → Unseen m m₁ Y

/-- A test gives a truth value. -/
theorem Truth.casts {σ : Cells} {L : Foot} {v : Val} {t : Ctypes.type} {b : Bool} (h : Truth σ L v t b) :
    Casts σ L v t type_bool (Val.of_bool b) := fun k hv => by
  refine ⟨Val.of_bool b, ?_, by cases b <;> exact .inject_int _⟩
  rw [show type_bool = .Tint .IBool .Signed noattr from rfl, cast_bool_bool_val, h k hv]

variable {s t u : Ctypes.type} {x y : Side} {r : Mem → Option (Out Item)} {N : Names}
  {v : Val} {X : Log} {i : Item}

/-- The second operand of a logical operator that the first one does not decide. -/
theorem second_fine {l : Option (Out Item)} {a f : expr} {w : Val} {c : Bool} (hy : Later S good j y r)
    (ht : typeof y.value = t) (ha : rvalue N.toComposites (calm s) l = some (w, m₁, X)) (hs : typeof a = s)
    (hc : bool_val w (calm s) m₁ = some c)
    (hP : Reach S m (fun σ σ' X W R T => Den S j σ .RV a w σ' X W R T) m₁ X) (hg : good m₁)
    (h : evalSecond N.toComposites (calm t) X (r m₁) = some (i, m₂, Z))
    (hf : ∀ σ σ₁ σ₂ A B C D R₁ R₂ L w' u T U, Den S j σ .RV a w σ₁ A B R₁ T → Truth σ₁ L w (typeof a) c →
      Den S j σ₁ .RV y.value w' σ₂ C D R₂ U → Split S B D → Casts σ₂ L w' (typeof y.value) type_bool u →
      Den S j σ .RV f u σ₂ (join (join A C) L) (join B D) (also R₁ R₂) (T ++ U)) :
    Shows S j m (.right f) i m₂ Z := by
  obtain ⟨⟨w', m₃, Y⟩, hw, h⟩ := bind_inv h
  obtain ⟨c', hc', h⟩ := bind_inv h
  cases h
  have hR := (hy m₁ hg).value ht hw
  refine ⟨_, rfl, ((hP.then hR).ask ?_).settle⟩
  rintro σ σ₂ _ _ _ _ hl₂ ⟨σ₁, A, B, C, D, R₁, R₂, T, U, hl, h₁, h₂, hd, rfl, rfl, rfl, rfl⟩
  refine hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ ?_ h₂ hd ?_
  · rw [hs]
    exact (hl.tells (fun _ => hR.past.valid) fun _ _ h => Reads.append.mpr (.inl h)).test (rvalue_looked ha) hc
  · rw [ht]
    exact Truth.casts ((hl₂.tells (fun _ => id) fun _ _ h => Reads.append.mpr (.inr h)).test (rvalue_looked hw) hc')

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
    refine ⟨_, rfl, (h₁.both (PX v) (PY w) h₂ hap (fun hs => hb hm h₁.past hs hw hap)).ask ?_⟩
    rintro σ _ _ _ _ _ hl ⟨σ₁, σ₂, A, B, C, D, R₁, R₂, T, U, ha, hb, hd, hk, rfl, rfl, rfl, rfl⟩
    refine .binop ha hb hd hk ?_
    rw [hx, hty, he]
    exact hl.told.binop ((rvalue_looked hv).left _) ((rvalue_looked hw).right _) hc
  have update : ∀ {q}, CSemantics.Scalars.binary op = .update q → evalBinary N.toComposites op (calm s) (calm t) p l r = (do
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
    intro q hop he' l' o' hl ho''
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
    have hap : apart X Y := by
      rw [apart, List.all_append, Bool.and_eq_true] at hap
      exact hap.1
    have h₃ := read_store (S := S) hi htg he hf ha
    refine ⟨_, rfl, Reach.log (((h₁.both (Proper.den hS (.LV g) l' _) (PY v) h₂ hap
      (fun hs => hb hm h₁.past hs hv hap)).then h₃).ask ?_) ?_ ?_ ?_ ?_ ?_⟩
    · rintro σ σ₂ _ _ _ _ _ ⟨_, _, _, C, D, _, _, _, _, hl,
        ⟨σa, σb, A, B, A', B', R₁, R₂, T, U, ha, hb, hd, hk, rfl, rfl, rfl, rfl⟩,
        ⟨F, G, hF, hG, rfl, rfl, rfl⟩, _, rfl, rfl, rfl, rfl⟩
      rw [List.append_nil, also_idle]
      have tell := hl.tells (Z := X ++ Y ++ (R ++ Z)) (fun _ => h₃.past.valid) fun _ _ h => Reads.append.mpr (.inl h)
      refine .update (u := c) ha hs hb hd hk hF ?_ ?_ hG
      · rw [hty, he]
        exact tell.free (fun M => update_free hop ..) hc
      · refine tell.casts (fun M hM => ?_) (by rwa [calm_cast] at hw)
        rw [← calm_cast, ← calm_cast (m := m₂)]
        cases hbool : isBool (calm s) with
        | false => exact cast_free hbool ..
        | true =>
          refine cast_seen (fun b o e => ?_) ..
          subst e
          obtain ⟨⟨p, rfl⟩, ht⟩ := update_pointer hop
            (fetch_bool hbool (fun x hx => by subst hx; cases hi) hf) hc
          exact ((rvalue_looked hv).right X).seen hM ht _ _ rfl
    iterate 3
      intro c i
      simp only [Reads.append, Sets.append, Writes.append]
      tauto
    · simp only [events_append, fetch_events hf, List.nil_append, List.append_assoc]
    · intro r
      simp only [Upd.append]
      tauto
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
    cases c <;> cases hi
    refine ⟨_, _, _, _, rfl, rfl, trivial, (h₁.both (PX v) (PY w) h₂ hap (fun hs => hb hm h₁.past hs hw hap)).ask ?_⟩
    rintro σ _ _ _ _ _ hl ⟨σ₁, σ₂, A, B, C, D, R₁, R₂, T, U, ha, hb, hd, hk, rfl, rfl, rfl, rfl⟩
    refine .deref (.binop ha hb hd hk ?_)
    rw [hx, hty, he]
    exact hl.told.free (op := .Oadd) (fun M => add_free ..) hc
  | Ocomma =>
    cases ht
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    cases hr
    have h₁ := h.load hx hv
    have h₂ := (hy m₁ (hg.load hv)).load hty hw
    exact ⟨_, rfl, (h₁.seq h₂ fun σ σ₁ σ₂ A B C D R₁ R₂ T U _ ha hb hd => .comma ha rfl hb hd).settle⟩
  | Ologand =>
    cases ht
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨c, hc, hr⟩ := bind_inv hr
    have h₁ := h.value hx hv
    cases c with
    | true =>
      exact second_fine hy hty hv hx hc h₁ (hg.value hv) hr fun σ σ₁ σ₂ A B C D R₁ R₂ L w u T U ha ht hb hd hu =>
        .andTrue ha ht hb hd hu
    | false =>
      cases hr
      refine ⟨_, rfl, ?_⟩
      have := (h₁.ask (Q := fun σ σ' X W R T => Den S j σ .RV (.Eseqand x.value y.value u) (Val.of_bool false) σ' X W R T)
        fun σ σ' A B R T hl hd => .andFalse hd (by rw [hx]; exact hl.told.test (rvalue_looked hv) hc))
      rw [← List.append_nil X] at this
      simpa using this.settle
  | Ologor =>
    cases ht
    obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
    obtain ⟨c, hc, hr⟩ := bind_inv hr
    have h₁ := h.value hx hv
    cases c with
    | false =>
      exact second_fine hy hty hv hx hc h₁ (hg.value hv) hr fun σ σ₁ σ₂ A B C D R₁ R₂ L w u T U ha ht hb hd hu =>
        .orFalse ha ht hb hd hu
    | true =>
      cases hr
      refine ⟨_, rfl, ?_⟩
      have := (h₁.ask (Q := fun σ σ' X W R T => Den S j σ .RV (.Eseqor x.value y.value u) (Val.of_bool true) σ' X W R T)
        fun σ σ' A B R T hl hd => .orTrue hd (by rw [hx]; exact hl.told.test (rvalue_looked hv) hc))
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
    rw [htg.item hi] at hw
    have h₃ := store_item (S := S) hi htg he ha
    refine ⟨_, rfl, ((h₁.both (Proper.den hS (.LV g) l' _) (PY v) h₂ hap (fun hs => hb hm h₁.past hs hv hap)).then h₃).ask ?_⟩
    rintro σ σ₂ _ _ _ _ _ ⟨_, _, _, C, D, _, _, _, _, hl,
      ⟨σa, σb, A, B, A', B', R₁, R₂, T, U, ha, hb, hd, hk, rfl, rfl, rfl, rfl⟩,
      ⟨hG, rfl, rfl⟩, _, rfl, rfl, rfl, rfl⟩
    rw [List.append_nil, also_idle]
    refine .assign ha hs hb hd hk ?_ hG.still
    rw [hty]
    refine (hl.tells (Z := X ++ Y ++ Z) (fun _ => h₃.past.valid) fun _ _ h => Reads.append.mpr (.inl h)).casts
      (fun M hM => ?_) (by rwa [calm_cast] at hw)
    rw [← calm_cast, ← calm_cast (m := m₂)]
    exact cast_looked ((rvalue_looked hv).right X) hM
  | Oadd | Osub | Omul | Odiv | Omod | Oand | Oor | Oxor | Oshl | Oshr | Oeq | One | Olt | Ogt
  | Ole | Oge => cases ht; exact value rfl
  | _ =>
    obtain ⟨l', hl, ht⟩ := bind_inv ht
    obtain ⟨o', ho, ht⟩ := bind_inv ht
    cases ht
    exact update rfl rfl l' o' hl ho

/-! ## Conversions, conditional expressions and calls -/

theorem converted_reach {e : Option (Out Item)} (h : Fine S j m x e)
    (hx : typeof x.value = s) (hc : converted N.toComposites (calm s) t e = some (v, m₁, X)) :
    ∃ w, Reach S m (fun σ σ' A B R T => Den S j σ .RV x.value w σ' A B R T) m₁ X ∧
      ∀ {Z σ L}, Tells m₁ Z σ L → (∀ b o, Reads X b o → Reads Z b o) → Casts σ L w s t v := by
  obtain ⟨⟨w, m₂, Y⟩, hv, hc⟩ := bind_inv hc
  obtain ⟨u, hu, hc⟩ := bind_inv hc
  cases hc
  refine ⟨w, h.operand hx hv, fun ht hZ => ht.casts (fun M hM => ?_) (by rwa [calm_cast_left] at hu)⟩
  unfold CSemantics.Objects.operand at hv
  split at hv
  · obtain ⟨Z, hZ', hr⟩ := rvalue_looked hv
    rw [← calm_cast_left, ← calm_cast_left (m := m₁)]
    exact cast_looked ⟨Z, hZ', fun b o h => hZ b o (hr b o h)⟩ hM
  · rename_i hb
    exact cast_free (by simpa using hb) ..

theorem Casts.calm_right {σ : Cells} {L : Foot} {v w : Val} (h : Casts σ L v s (calm t) w) : Casts σ L v s t w :=
  fun k hv => by
    have := h k hv
    rwa [← calm_cast_left, calm_cast] at this

theorem conditional_fine {q s t u : Ctypes.type} {x y z : Side} {c : Option (Out Item)}
    {a b : Mem → Option (Out Item)} (h : Fine S j m x c) (hg : Ends good c) (hy : Later S good j y a) (hz : Later S good j z b)
    (hx : typeof x.value = q) (hs : typeof y.value = s) (ht : typeof z.value = t) :
    Fine S j m (.right (.Econdition x.value y.value z.value u))
      (evalConditional N.toComposites (calm q) (calm s) (calm t) (calm u) c a b) := by
  intro i m' Z hr
  obtain ⟨⟨v, m₁, X⟩, hv, hr⟩ := bind_inv hr
  obtain ⟨f, hf, hr⟩ := bind_inv hr
  have h₁ := h.value hx hv
  have both : ∀ {p : Side} {d : Mem → Option (Out Item)} {t' : Ctypes.type} {w : Val} {Y : Log}, Later S good j p d →
      typeof p.value = t' → converted N.toComposites (calm t') (calm u) (d m₁) = some (w, m', Y) →
      p.value = (if f then y.value else z.value) →
      Reach S m (fun σ σ' X W R T => Den S j σ .RV (.Econdition x.value y.value z.value u) w σ' X W R T) m'
        (settle X ++ Y) := by
    intro p d t' w Y hp hty hw he
    obtain ⟨w', hR, hc⟩ := converted_reach (hp m₁ (hg.value hv)) hty hw
    refine ((h₁.then hR).ask ?_).settle
    rintro σ σ₂ _ _ _ _ hl₂ ⟨σ₁, A, B, C, D, R₁, R₂, T, U, hl, ha, hb, hd, rfl, rfl, rfl, rfl⟩
    rw [he] at hb hty
    refine .cond (flag := f) ha ?_ hb hd ?_
    · rw [hx]
      exact (hl.tells (fun _ => hR.past.valid) fun _ _ h => Reads.append.mpr (.inl h)).test (rvalue_looked hv) hf
    · rw [hty]
      exact Casts.calm_right (hc hl₂.told fun _ _ h => Reads.append.mpr (.inr h))
  cases f with
  | true =>
    simp only [if_true] at hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    cases hr
    exact ⟨_, rfl, both hy hs hw rfl⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at hr
    obtain ⟨⟨w, m₂, Y⟩, hw, hr⟩ := bind_inv hr
    cases hr
    exact ⟨_, rfl, both hz ht hw rfl⟩

/-- Converted arguments. -/
def FineArgs (S : Site) (j : Val.Meminj) (m : Mem) (el : exprlist) (ts : List Ctypes.type)
    (r : Option (Out (List Val))) : Prop :=
  ∀ vs m₁ Z, r = some (vs, m₁, Z) →
    Reach S m (fun σ σ' X W R T => DenArgs S j σ el ts vs σ' X W R T) m₁ Z

theorem more_fine (hS : Local S) {e : Option (Out Item)}
    {el : exprlist} {ts : List Ctypes.type} {rs : Mem → Option (Out (List Val))}
    (h : Fine S j m x e) (hx : typeof x.value = s)
    (hg : Ends good e) (hs : ∀ m, good m → FineArgs S j m el ts (rs m))
    (hb : ∀ {m₁ m₂ X Y vs}, Past m m₁ X → Shifts m m₁ X → rs m₁ = some (vs, m₂, Y) → apart X Y → Unseen m m₁ Y) :
    FineArgs S j m (.Econs x.value el) (t :: ts) (evalMore (converted N.toComposites (calm s) t e) rs) := by
  intro vs m' Z hr
  obtain ⟨⟨w, m₁, X⟩, hw, hr⟩ := bind_inv hr
  obtain ⟨⟨ws, m₂, Y⟩, hws, hr⟩ := bind_inv hr
  obtain ⟨hap, hr⟩ := guard_inv hr
  cases hr
  obtain ⟨v, h₁, hc⟩ := converted_reach h hx hw
  have hg' : good m₁ := by
    obtain ⟨⟨_, _, _⟩, hv, hw⟩ := bind_inv hw
    obtain ⟨_, _, hw⟩ := bind_inv hw
    cases hw
    exact hg.operand hv
  have h₂ := hs _ hg' _ _ _ hws
  refine (h₁.both (Proper.den hS .RV x.value v) (Proper.args hS el ts ws) h₂ hap (fun hs => hb h₁.past hs hws hap)).ask ?_
  rintro σ _ _ _ _ _ hl ⟨σ₁, σ₂, A, B, C, D, R₁, R₂, T, U, ha, hb, hd, hk, rfl, rfl, rfl, rfl⟩
  refine .cons ha ?_ hb hd hk
  rw [hx]
  exact hc (hl.before (Z := X ++ Y) h₂.past hap fun _ _ h => Reads.append.mpr (.inl h)) fun _ _ => id

theorem call_fine {φ : Oracle} (hS : Local S)
    (hφ : ∀ {b t vs m v m₁ Z}, closed m vs → φ b t vs m = some (v, m₁, Z) →
      Reach S m (fun σ σ' X W R T => S.call b t vs σ v σ' X W R T) m₁ Z)
    {f : Option (Out Item)} {el : exprlist} {args : Mem → List Ctypes.type → Option (Out (List Val))}
    (h : Fine S j m x f) (hx : typeof x.value = t)
    (hg : Ends good f)
    (ha : ∀ {m ts vs m₁ Z}, good m → args m ts = some (vs, m₁, Z) → closed m₁ vs)
    (hs : ∀ m ts, good m → FineArgs S j m el ts (args m ts))
    (hb : ∀ {m₁ m₂ X Y ts vs}, Past m m₁ X → Shifts m m₁ X → args m₁ ts = some (vs, m₂, Y) → apart X Y → Unseen m m₁ Y) :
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
      (fun hs => hb h₁.past hs hvs hap)).seq (hφ (ha (hg.load hv) hvs) hw) ?_).settle⟩
    rintro σ _ σ₂ _ _ C D _ _ _ _ _ ⟨σa, σb, A, B, A', B', R₁, R₂, T, U, ha, hb, hd, hk, rfl, rfl, rfl, rfl⟩ hG hd'
    exact .call ha (by rw [hx]; exact hc) hb hd hk hG hd'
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
  have h₁ : Reach S m (fun σ σ' X W R T => Den S j σ .RV
      (.Evalof (.Evar a (.Tfunction us r' cc')) (.Tfunction us r' cc')) (.Vptr b' POfs.zero) σ' X W R T) m [] :=
    .idle fun σ => by
      have := Den.fetch (S := S) (j := j) (σ := σ) (.name hfind) rfl (.reference rfl)
      rwa [join_no] at this
  have h₂ := hs _ _ hm _ _ _ hvs
  refine ⟨_, rfl, ((h₁.both (Proper.den T.local_ .RV _ _) (Proper.args T.local_ _ _ _) h₂ hap
    (fun hs => T.unseenArgs hm h₁.past hs hvs hap)).seq (T.call (T.args hm hvs).2 hw') ?_).settle⟩
  rintro σ _ σ₂ _ _ C D _ _ _ _ _ ⟨σa, σb, A, B, A', B', R₁, R₂, T, U, ha, hb, hd, hk, rfl, rfl, rfl, rfl⟩ hG hd'
  exact .call ha rfl hb hd hk hG hd'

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
  obtain ⟨⟨_, ht⟩, habs, rfl, hZ⟩ := back hb hw
  cases ht
  unfold trAbsolute at hg
  split at hg <;> try contradiction
  split at hg <;> try contradiction
  rename_i a hta
  cases hg
  refine ⟨_, rfl, ((ha _ _ hm _ _ _ hvs).map ?_).log ?_ ?_ ?_ ?_ ?_⟩
  · intro σ σ' A B R T hd
    cases hd with
    | cons hd hc hn _ hk =>
      cases hn
      cases hk.eq.trans (merge_after T.local_ hd)
      rw [join_no, join_no, also_idle, List.append_nil]
      refine .unop hd fun k hi => ?_
      obtain ⟨w', hw', hx⟩ := hc k hi
      obtain ⟨x, rfl, hx'⟩ := absolute_cast hta hw'
      refine ⟨_, hx', ?_⟩
      rcases habs with rfl | ⟨x, h, rfl⟩
      · exact .val_inject_undef _
      · cases h; cases hx; exact .inject_float _
  · intro b o h
    simp only [List.nil_append, Reads.append, Reads.settle]
    exact .inl h
  · intro b o h
    simp only [List.nil_append, Sets.append, Sets.settle]
    exact .inl h
  · intro b o h
    simp only [List.nil_append, Writes.append, Writes.settle]
    exact .inl h
  · simp only [List.nil_append, events_append, events_settle, hZ, List.append_nil]
  · intro r h
    simp only [List.nil_append, Upd.append, Upd.settle]
    exact .inl h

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
          split at hv <;> first | contradiction | (cases hv; constructor))⟩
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
      obtain ⟨w, hR, hc⟩ := converted_reach (tr_fine T a y hy m hm) rfl hv
      exact ⟨_, rfl, hR.ask fun σ σ' A B R T hl hd => .cast hd (Casts.calm_right (hc hl.told fun _ _ => id))⟩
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
