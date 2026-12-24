/-
  Calls with structure results and their normal form. `Ready w Γ k ts` says
  that the function has objects of the types `ts`, and that nothing stands
  for them on the left. ObjectTempPass has the simulation of expressions.
-/
import LCC.Cparser.ObjectTempMemory

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block)
open Ctypes (access_mode)
open Scalars (Fits)

variable {E S T U : Block → Prop} {X Y : Log} {w u : World} {Γ Γ' : Ctx} {base k : Nat}

/-! ## Activations -/

/-- The right side knows at least what the left one knows, and owns its objects. -/
structure CtxT (w : World) (Γ Γ' : Ctx) : Prop where
  names : Γ.names = Γ'.names
  literal : ∀ c b, Γ.layout.literal c = some b → ∃ b', Γ'.layout.literal c = some b' ∧ w.maps b b'
  call : OracleT w Γ.call Γ'.call
  find : ∀ i b, Γ.find i = some b → ∃ b', Γ'.find i = some b' ∧ w.maps b b'
  room : ∀ i s, Γ.slots.lookup i = some s → Room w s
  valid : ∀ i s, Γ'.slots.lookup i = some s → valid_block w.right s.1
  own : ∀ i s, Γ'.slots.lookup i = some s → Mem.Owns w.right s.1 s.2
  once : ∀ i j s t, Γ'.slots.lookup i = some s → Γ'.slots.lookup j = some t → s.1 = t.1 → i = j
  solo : ∀ i j b, Γ.find i = some b → Γ.find j = some b → i = j
  strings : ∀ c i b, Γ.layout.literal c = some b → Γ.find i ≠ some b

theorem CtxT.mono (h : Ext w u) (k : CtxT w Γ Γ') : CtxT u Γ Γ' where
  names := k.names
  literal c b e := let ⟨b', h', hb⟩ := k.literal c b e; ⟨b', h', h.maps hb⟩
  call := k.call.mono h
  find i b e := let ⟨b', h', hb⟩ := k.find i b e; ⟨b', h', h.maps hb⟩
  room i s e := let ⟨b', hb, hp⟩ := k.room i s e
    ⟨b', h.maps hb, h.keeps (Mem.valid_block_inject_2 hb w.inj) hp⟩
  valid i s e := h.right (k.valid i s e)
  own i s e := h.keeps (k.valid i s e) (k.own i s e)
  once := k.once
  solo := k.solo
  strings := k.strings

theorem CtxT.type (h : CtxT w Γ Γ') (e : C.exp) : Γ'.type e = Γ.type e := by
  simp only [Ctx.type, h.names]

/-! ## The objects for results -/

/-- The blocks of the new objects from `k` on. -/
def Sites (Γ' : Ctx) (base k n : Nat) (b : Block) : Prop :=
  ∃ i s, k ≤ i ∧ i < k + n ∧ Γ'.slots.lookup (base + i) = some s ∧ s.1 = b

theorem Sites.mono {k n k' n' : Nat} (h₁ : k' ≤ k) (h₂ : k + n ≤ k' + n') :
    ∀ b, Sites Γ' base k n b → Sites Γ' base k' n' b :=
  fun _ ⟨i, s, hk, hn, h⟩ => ⟨i, s, Nat.le_trans h₁ hk, Nat.lt_of_lt_of_le hn h₂, h⟩

theorem Sites.valid (h : CtxT w Γ Γ') {k n : Nat} : ∀ b, Sites Γ' base k n b → valid_block w.right b :=
  fun _ ⟨_, _, _, _, h₁, h₂⟩ => h₂ ▸ h.valid _ _ h₁

theorem Sites.apart (h : CtxT w Γ Γ') {k n k' n' : Nat} (hk : k + n ≤ k' ∨ k' + n' ≤ k) :
    ∀ b, Sites Γ' base k n b → ¬ Sites Γ' base k' n' b := by
  rintro b ⟨i, s, h₁, h₂, h₃, rfl⟩ ⟨j, t, h₄, h₅, h₆, h₇⟩
  have := h.once _ _ _ _ h₃ h₆ h₇.symm
  omega

/-- There is an object with the size of the type for each result. -/
def Sited (Γ' : Ctx) (base : Nat) : Nat → List C.typ → Prop
  | _, [] => True
  | k, t :: ts =>
      (∃ ct σ, Γ'.names.type t = some ct ∧ Γ'.slots.lookup (base + k) = some (σ, Γ'.names.size ct)) ∧
        Sited Γ' base (k + 1) ts

theorem sited_append {xs ys : List C.typ} : ∀ {k : Nat},
    Sited Γ' base k (xs ++ ys) ↔ Sited Γ' base k xs ∧ Sited Γ' base (k + xs.length) ys := by
  induction xs with
  | nil => simp [Sited]
  | cons x xs ih =>
    intro k
    simp only [List.cons_append, Sited, ih, List.length_cons, and_assoc,
      show k + 1 + xs.length = k + (xs.length + 1) by omega]

variable {base : Plan}

structure Ready (w : World) (Γ' : Ctx) (base : Plan) (k : Nat) (ts : List C.typ) : Prop where
  sited : Sited Γ' base k ts
  vacant : Vacant w (Sites Γ' base k ts.length)
  near : base.late = true → ∃ calm, LocalOracle Γ'.call calm

variable {xs ys ts : List C.typ}

theorem Ready.fst (h : Ready w Γ' base k (xs ++ ys)) : Ready w Γ' base k xs :=
  ⟨(sited_append.mp h.sited).1, fun b hb => h.vacant b (hb.mono (Nat.le_refl _) (by simp) b), h.near⟩

theorem Ready.snd (h : Ready w Γ' base k (xs ++ ys)) : Ready w Γ' base (k + xs.length) ys :=
  ⟨(sited_append.mp h.sited).2, fun b hb => h.vacant b (hb.mono (by omega) (by simp; omega) b), h.near⟩

theorem fst_sites : ∀ b, Sites Γ' base k xs.length b → Sites Γ' base k (xs ++ ys).length b :=
  Sites.mono (Nat.le_refl _) (by simp)

theorem snd_sites : ∀ b, Sites Γ' base (k + xs.length) ys.length b → Sites Γ' base k (xs ++ ys).length b :=
  Sites.mono (by omega) (by simp; omega)

/-- Objects that get no partner stay free. -/
theorem Ready.later (hΓ : CtxT w Γ Γ') (h : Ready w Γ' base k ts) (hu : Into S X w u)
    (hS : ∀ b, S b → ¬ Sites Γ' base k ts.length b) : Ready u Γ' base k ts :=
  ⟨h.sited, fun b hb c d hc => by
    cases hw : w.map c with
    | none => exact hS b ((hu.fresh hw hc).2 (hb.valid hΓ b)).1 hb
    | some x =>
      have := hu.incr (b := c) (b' := x.1) (d := x.2) hw
      rw [hc] at this; cases this
      exact h.vacant _ hb _ _ hw, h.near⟩

theorem Ready.le (hΓ : CtxT w Γ Γ') (h : Ready w Γ' base k ts) (hu : w ≤ u) : Ready u Γ' base k ts :=
  h.later (S := no) (X := []) hΓ (.of hu) fun _ h => h.elim

/-! ## A call that fills an object -/

/-- The right side has the result in `σ`. -/
def Stored (σ : Block) (s : Ctypes.type) (u : World) (c : Block) (i : Item) : Prop :=
  u.maps c σ ∧ access_mode s = .By_copy ∧ ∃ v, i = .value v

variable {K : Composites} {φ ψ : Oracle} {t s : Ctypes.type}

theorem fill_simT {σ : Block} (hφ : OracleT w φ ψ) {f f' : Option (Out Item)}
    {as as' : Mem → List Ctypes.type → Option (Out (List Val))} (hf : SimT no S w ItemRel f f')
    (ha : ∀ ts, NextT no S T w ListRel (as · ts) (as' · ts)) (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b)
    {args' : Mem → List Ctypes.type → Option (Out (List Val))}
    (hargs : ∀ p ts r cc, Cop.classify_fun t = .fun_case_f (p :: ts) r cc → ∀ m,
      args' m (p :: ts) = evalMore (some (.Vptr σ POfs.zero, m, [])) fun m => as' m ts)
    (hs : access_mode s = .By_copy) (hv : ∀ c d, w.map c ≠ some (σ, d)) (hσ : valid_block w.right σ)
    (hp : Mem.Owns w.right σ (K.size s))
    (hS' : ¬ S σ) (hT' : ¬ T σ) (hU : U σ) :
    SimT no U w (Stored σ s) (fill K φ t s f as) (evalCall K ψ t f' args') := by
  have id : ∀ b, U b → U b := fun _ h => h
  refine (load_simT hf).bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv'⟩
  cases v with
  | Vptr b o =>
    obtain ⟨b', rfl, hb⟩ := u.ptr_rel hv'
    refine guard_fits (fun h => h) fun _ => ?_
    split
    · rename_i p ts r cc hc
      simp only [hc, hargs p ts r cc hc]
      intro z hz
      obtain ⟨⟨vs, _, Y⟩, hvs, hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨⟨vs', _, Y'⟩, hvs', u₂, hu₂, rfl, rfl, hY, hr⟩ := ha ts u _ hu _ hvs
      refine (show Fits _ _ _ from ?_) z hz
      have he : evalMore (some (.Vptr σ POfs.zero, u.right, [])) (fun m => as' m ts) =
          some (.Vptr σ POfs.zero :: vs', u₂.right, Y') := by
        simp only [evalMore, Option.bind_eq_bind, Option.bind_some, hvs']
        rfl
      rw [he]
      have hw₂ := hu.toExt.trans hu₂.toExt
      have hX := hX.ext hu₂.toExt
      refine guard_fits (fun h => hX.apart hY h) fun _ => ?_
      have hv₂ : ∀ c d, u₂.map c ≠ some (σ, d) := by
        intro c d hc
        have key : ∀ {w₁ w₂ : World} {R : Block → Prop} {Z : Log}, Into R Z w₁ w₂ → ¬ R σ →
            valid_block w₁.right σ → w₂.map c = some (σ, d) → w₁.map c = some (σ, d) := by
          intro w₁ w₂ R Z hi hR hv h
          cases h₁ : w₁.map c with
          | none => exact absurd ((hi.fresh h₁ h).2 hv).1 hR
          | some x => rw [← h]; exact (hi.incr (b := c) (b' := x.1) (d := x.2) h₁).symm
        exact hv c d (key hu hS' hσ (key hu₂ hT' (hu.right hσ) hc))
      obtain ⟨u₃, hu₃, h₁, h₂, h₃⟩ := partner (S := U) (X := []) (n := K.size s) hv₂ (hw₂.right hσ)
        (hw₂.keeps hσ hp) hU
      revert h₁ h₃ hu₃
      generalize Mem.alloc u₂.left 0 (K.size s) = q
      obtain ⟨m, c⟩ := q
      intro hu₃ h₁ h₃
      dsimp only at h₁ h₃ hu₃
      subst h₁
      dsimp only
      rw [h₂]
      refine (hφ u₃ (hw₂.trans hu₃.toExt) b b' (hu₃.toExt.maps (hu₂.toExt.maps hb)) _ _ _
        (.cons (u₃.rel_ptr h₃ _) (hu₃.toExt.list hr))).bind ?_
      rintro ⟨x, _, Z⟩ ⟨x', _, Z'⟩ ⟨u₄, hu₄, rfl, rfl, hZ, hx⟩
      have h₁₂ := hu.then hu₂ hS hT (Z := settle (X ++ Y)) (by marks) (by marks)
      refine SimT.done ((h₁₂.then hu₃ id id (Z := settle (X ++ Y) ++ mark c :: Z) (by marks) ?_).then hu₄
        id (T := no) (fun _ h => h.elim) (.refl _) (by marks))
        (((hX.append hY).ext (hu₃.toExt.trans hu₄.toExt)).settle.append (.left hZ))
        ⟨hu₄.toExt.maps h₃, hs, _, rfl⟩
      intro b hb
      have : b ∈ made [mark c] := hb
      rw [made_append]
      refine List.mem_append_right _ ?_
      rw [show mark c :: Z = [mark c] ++ Z from rfl, made_append]
      exact List.mem_append_left _ this
    · exact .none
  | _ => exact .none

theorem result_type {t s : Ctypes.type} (h : result t = some s) :
    access_mode s = .By_copy ∧
      ∃ a ts r cc, Cop.classify_fun t = .fun_case_f (.Tpointer s a :: ts) r cc := by
  unfold result at h
  split at h
  · rename_i hc
    split at h
    · cases h; exact ⟨rfl, _, _, _, _, hc⟩
    · contradiction
  · rename_i hc
    split at h
    · cases h; exact ⟨rfl, _, _, _, _, hc⟩
    · contradiction
  · contradiction

/-! ## The normal form of expressions -/

section Pass
variable {N : Names}

theorem mk_etyp (d : C.exp_desc) (t : C.typ) : (C.exp.mk d t).etyp = t := rfl

@[simp] theorem assignment_etyp (late : Bool) (a b a' b' : C.exp) (u t : C.typ) :
    (assignment N late a b a' b' u t).etyp = t := by
  unfold assignment; split <;> rfl

@[simp] theorem setting_etyp (late : Bool) (a b a' b' : C.exp) (u t : C.typ) :
    (setting N late a b a' b' u t).etyp = t := by
  unfold setting; split
  · rfl
  · exact assignment_etyp ..

@[simp] theorem pass_etyp (k : Nat) (e : C.exp) : (pass N base k e).etyp = e.etyp := by
  rcases e with ⟨d, t⟩
  cases d with
  | EBinop op a b u =>
    simp only [pass]
    split
    · exact assignment_etyp ..
    · rfl
    · rfl
  | ECall f as => simp only [pass]; split <;> rfl
  | _ => simp only [pass] <;> rfl

theorem passList_etyp : ∀ (k : Nat) (es : List C.exp),
    (passList N base k es).map (·.etyp) = es.map (·.etyp)
  | _, [] => rfl
  | k, e :: es => by simp only [passList, List.map_cons, pass_etyp, passList_etyp k es]

theorem fixed_pass (k : Nat) : ∀ {a : C.exp}, fixed a → pass N base k a = a ∧ temps N a = []
  | .mk (.EVar _) _, _ => ⟨by simp only [pass], by simp only [temps]⟩
  | .mk (.EUnop (.Odot _) e) _, h => by
      have := fixed_pass k (a := e) (by simpa only [fixed] using h)
      simp only [pass, temps, this, and_self]

theorem reading_ends {N : Names} : ∀ {a : C.exp}, reading a → ends N a = false
  | .mk (.EBinop op a b _) _, h => by
      simp only [reading, Bool.and_eq_true] at h
      have := reading_ends (N := N) h.2.2
      cases op <;> first | exact this | rfl
  | .mk (.EConst _) _, _ | .mk (.EVar _) _, _ | .mk (.ESizeof _) _, _ | .mk (.EAlignof _) _, _
  | .mk (.EUnop _ _) _, _ | .mk (.ECast _ _) _, _ | .mk (.EConditional _ _ _) _, _ => rfl
  | .mk (.ECall _ _) _, h | .mk (.ECompound _ _) _, h => by simp [reading] at h

theorem reading_pass : ∀ {a : C.exp} (k : Nat), reading a → pass N base k a = a ∧ temps N a = []
  | .mk (.EConst _) _, _, _ | .mk (.ESizeof _) _, _, _ | .mk (.EAlignof _) _, _, _ | .mk (.EVar _) _, _, _ =>
      ⟨by simp only [pass], by simp only [temps]⟩
  | .mk (.EUnop _ e) _, k, h => by
      simp only [reading, Bool.and_eq_true] at h
      simp only [pass, temps, reading_pass k h.2, and_self]
  | .mk (.ECast _ e) _, k, h => by
      simp only [reading] at h
      simp only [pass, temps, reading_pass k h, and_self]
  | .mk (.EConditional c a b) _, k, h => by
      simp only [reading, Bool.and_eq_true] at h
      have hb := reading_pass (a := b) k h.2.2
      have ha := reading_pass (a := a) k h.2.1
      have hc := reading_pass (a := c) k h.1
      simp only [pass, temps, ha, hb, hc, List.length_nil, Nat.add_zero, List.append_nil, and_self]
  | .mk (.EBinop op a b _) _, k, h => by
      simp only [reading, Bool.and_eq_true] at h
      have hb := reading_pass (a := b) k h.2.2
      have ha := reading_pass (a := a) k h.2.1
      simp only [pass, temps, ha, hb, List.length_nil, Nat.add_zero, List.append_nil, and_true]
      split
      · simp [Scalars.binary] at h
      · rw [effect_same (reading_ends h.2.1)]
      · rfl

/-- The member of an object. -/
def Item.member (K : Composites) (f : String) (t : Ctypes.type) (i : Item) : Option Item :=
  i.base.bind fun p => Objects.member K f t p.1 p.2

/-- A fixed object is found without a change. -/
theorem fixed_fits (hΓ : CtxT w Γ Γ') : ∀ {a : C.exp}, fixed a → ∃ r r' : Option Item,
    (∀ m, eval Γ m a = r.map fun i => (i, m, [])) ∧
    (∀ m, Objects.eval Γ' m a = r'.map fun i => (i, m, [])) ∧ Fits (ItemRel w) r r'
  | .mk (.EVar id) _, _ => by
      refine ⟨(Γ.find id.stamp).map (.place · POfs.zero), (Γ'.find id.stamp).map (.place · POfs.zero),
        fun m => ?_, fun m => ?_, fun i hi => ?_⟩
      · simp only [eval, Objects.eval]; cases Γ.find id.stamp <;> rfl
      · simp only [Objects.eval]; cases Γ'.find id.stamp <;> rfl
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hi
        obtain ⟨b', hb', hr⟩ := hΓ.find _ _ hb
        exact ⟨_, by rw [hb']; rfl, .place hr⟩
  | .mk (.EUnop (.Odot f) e) _, h => by
      obtain ⟨r, r', hr, hr', hf⟩ := fixed_fits hΓ (a := e) (by simpa only [fixed] using h)
      refine ⟨Γ.type e >>= fun t => r >>= Item.member Γ.names.toComposites f t,
        Γ.type e >>= fun t => r' >>= Item.member Γ.names.toComposites f t, fun m => ?_, fun m => ?_, ?_⟩
      · simp only [eval, hr, evalUnary]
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
      · simp only [Objects.eval, hr', evalUnary, hΓ.type, ← hΓ.names]
        cases Γ.type e with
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

theorem further_types (Γ : Ctx) (t : Ctypes.type) (as : List C.exp) :
    Γ.further t as = match Cop.classify_fun t with
      | .fun_case_f ts _ cc =>
          if cc.cc_vararg.isSome then
            ((as.map (·.etyp)).drop ts.length).mapM fun t =>
              (Γ.names.type t).map Ctypes.default_argument_conversion
          else some []
      | .fun_default => some [] := by
  unfold Ctx.further
  cases Cop.classify_fun t with
  | fun_default => rfl
  | fun_case_f ts r cc =>
    dsimp only
    split
    · rw [← List.map_drop, List.mapM_map]; rfl
    · rfl

end Pass

/-- What is known about the normal form of a call with a structure result. -/
def Result (base : Plan) (k : Nat) (w : World) (Γ Γ' : Ctx) (e : C.exp) : Prop :=
  ∃ ct i σ r c, pass Γ.names base k e =
      .mk (.EBinop .Ocomma c (.mk (.EVar (site base i)) e.etyp) e.etyp) e.etyp ∧
    c.etyp = .TVoid [] ∧ Γ.names.type e.etyp = some ct ∧ Γ'.find (base + i) = some σ ∧
    eval Γ w.left e = content Γ.names.toComposites ct r ∧
    SimT no (Sites Γ' base k (temps Γ.names e).length) w (Stored σ ct) r (Objects.eval Γ' w.right c)

/-- Any two values. -/
def Any (_ : World) (_ : α) (_ : β) : Prop := True

/-- The normal form without the value of the result. -/
def Dropped (base : Plan) (k : Nat) (w : World) (Γ Γ' : Ctx) (e : C.exp) : Prop :=
  ∀ t, Γ.names.type e.etyp = some t →
    ∃ t', Γ'.type (effect Γ.names e (pass Γ.names base k e)) = some t' ∧
      SimT no (Sites Γ' base k (temps Γ.names e).length) w Any
        (load Γ.names.toComposites t (eval Γ w.left e))
        (load Γ.names.toComposites t'
          (Objects.eval Γ' w.right (effect Γ.names e (pass Γ.names base k e))))

def Passed (base : Plan) (k : Nat) (w : World) (Γ Γ' : Ctx) (e : C.exp) : Prop :=
  SimT no (Sites Γ' base k (temps Γ.names e).length) w ItemRel (eval Γ w.left e)
    (Objects.eval Γ' w.right (pass Γ.names base k e)) ∧
  (isResult Γ.names e → Result base k w Γ Γ' e) ∧ Dropped base k w Γ Γ' e

theorem content_some {r : Option (Out Block)} {o : Out Item} (h : content K s r = some o) :
    ∃ c m X, r = some (c, m, X) ∧
      o = (.value (.Vptr c POfs.zero), m, X ++ span .read c POfs.zero (K.size s)) := by
  obtain ⟨⟨c, m, X⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases h; exact ⟨c, m, X, hr, rfl⟩

theorem fetch_copy {b : Block} {o : Ptrofs} {m : Mem} (h : access_mode s = .By_copy) :
    fetch K s m (.place b o) = some (.Vptr b o, span .read b o (K.size s)) := by
  simp only [fetch, h]

/-- The value of the object after the call. -/
theorem Result.sim {e : C.exp} (hΓ : CtxT w Γ Γ') (h : Result base k w Γ Γ' e) :
    SimT no (Sites Γ' base k (temps Γ.names e).length) w ItemRel (eval Γ w.left e)
      (Objects.eval Γ' w.right (pass Γ.names base k e)) := by
  obtain ⟨ct, i, σ, r, c, hp, hc, ht, hσ, he, hr⟩ := h
  rw [he, hp]
  intro o ho
  obtain ⟨c₀, _, X, rfl, rfl⟩ := content_some ho
  obtain ⟨⟨_, _, X'⟩, hc', u, hu, rfl, rfl, hX, hb, hs, v, rfl⟩ := hr _ rfl
  refine ⟨(.value (.Vptr σ POfs.zero), u.right, settle (X' ++ []) ++
    span .read σ POfs.zero (Γ.names.toComposites.size ct)), ?_, u, hu.weaken (fun _ h => h) (by marks),
    rfl, rfl, ?_, .value (u.rel_ptr hb _)⟩
  · simp only [Objects.eval, Ctx.type, mk_etyp, hc', ← hΓ.names, show c.etyp = _ from hc, ht,
      Names.type, site, hσ]
    simp only [evalBinary, Scalars.binary, load, Option.bind_eq_bind, Option.bind_some, fetch,
      Option.pure_def, hs]
    rfl
  · rw [List.append_nil]
    exact hX.complete.append (.span hb ..)

variable {α β : Type}

theorem Dropped.same {e : C.exp} (hΓ : CtxT w Γ Γ') (he : ends Γ.names e = false)
    (h : SimT no (Sites Γ' base k (temps Γ.names e).length) w ItemRel (eval Γ w.left e)
      (Objects.eval Γ' w.right (pass Γ.names base k e))) : Dropped base k w Γ Γ' e := by
  intro t ht
  rw [effect_same he]
  refine ⟨t, by simp only [Ctx.type, pass_etyp, ← hΓ.names, ht], ?_⟩
  exact (load_simT h).mono fun _ _ ⟨u, h₁, h₂, h₃, h₄, _⟩ => ⟨u, h₁, h₂, h₃, h₄, trivial⟩

theorem Dropped.result {e : C.exp} (hr : isResult Γ.names e) (h : Result base k w Γ Γ' e) :
    Dropped base k w Γ Γ' e := by
  intro t ht
  obtain ⟨ct, i, σ, r, c, hp, hc, ht', hσ, he, hr'⟩ := h
  rw [ht] at ht'; cases ht'
  simp only [hp, effect_result hr]
  refine ⟨.Tvoid, by simp only [Ctx.type, hc, Names.type], ?_⟩
  rw [he]
  intro o ho
  obtain ⟨⟨_, _, _⟩, ho₁, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨c₀, _, X, rfl, h₁⟩ := content_some ho₁
  cases h₁; cases ho
  obtain ⟨⟨_, _, X'⟩, hc', u, hu, rfl, rfl, hX, hb, hs, v, rfl⟩ := hr' _ rfl
  refine ⟨(v, u.right, X' ++ []), by rw [hc']; rfl, u, hu.weaken (fun _ h => h) (by marks), rfl, rfl,
    ?_, trivial⟩
  exact (hX.more _ _ _ _).append .nil

/-- An expression that is neither a comma nor a call with a structure result. -/
theorem Passed.of {e : C.exp} (hΓ : CtxT w Γ Γ') (he : ends Γ.names e = false)
    (hr : isResult Γ.names e = false)
    (h : SimT no (Sites Γ' base k (temps Γ.names e).length) w ItemRel (eval Γ w.left e)
      (Objects.eval Γ' w.right (pass Γ.names base k e))) : Passed base k w Γ Γ' e :=
  ⟨h, fun h => absurd h (by simp [hr]), .same hΓ he h⟩

theorem effect_simT {e : C.exp} (h : Passed base k w Γ Γ' e) (ht : Γ.names.type e.etyp = some t) :
    ∃ t', Γ'.type (effect Γ.names e (pass Γ.names base k e)) = some t' ∧
      SimT no (Sites Γ' base k (temps Γ.names e).length) w Any
        (load Γ.names.toComposites t (eval Γ w.left e))
        (load Γ.names.toComposites t'
          (Objects.eval Γ' w.right (effect Γ.names e (pass Γ.names base k e)))) := h.2.2 t ht

/-- Two commas whose values are not used. -/
theorem comma_drop {s s' t t' t₀ t₁ : Ctypes.type} {q q' : Option Ctypes.type} {l l' : Option (Out Item)}
    {r r' : Mem → Option (Out Item)} (hl : SimT no S w Any (load K s l) (load K s' l'))
    (hr : NextT no S T w Any (fun m => load K t (r m)) (fun m => load K t' (r' m)))
    (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b) :
    SimT no U w Any (load K t₀ (evalBinary K .Ocomma s t q l r))
      (load K t₁ (evalBinary K .Ocomma s' t' q' l' r')) := by
  simp only [evalBinary, Scalars.binary]
  intro o ho
  obtain ⟨_, h, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨_, _, X⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨x, _, Y⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  cases ho
  obtain ⟨⟨_, _, X'⟩, h₁', u, hu, rfl, rfl, hX, _⟩ := hl _ h₁
  obtain ⟨⟨x', _, Y'⟩, h₂', u₂, hu₂, rfl, rfl, hY, _⟩ := hr u _ hu _ h₂
  refine ⟨(x', u₂.right, (settle X' ++ Y') ++ []), ?_, u₂, hu.then hu₂ hS hT (by marks) (by marks),
    rfl, rfl, ((hX.ext hu₂.toExt).settle.append hY).append .nil, trivial⟩
  rw [h₁']
  simp only [Option.bind_eq_bind, Option.bind_some, h₂']
  rfl

theorem comma_simT {s' t : Ctypes.type} {q q' : Option Ctypes.type} {l l' : Option (Out Item)}
    {r r' : Mem → Option (Out Item)} (hl : SimT no S w Any (load K s l) (load K s' l'))
    (hr : NextT no S T w ItemRel r r') (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b) :
    SimT no U w ItemRel (evalBinary K .Ocomma s t q l r) (evalBinary K .Ocomma s' t q' l' r') := by
  simp only [evalBinary, Scalars.binary]
  refine hl.bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, _⟩
  refine (load_simT (hr u _ hu)).bind ?_
  rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
  exact SimT.done (hu.then hu₂ hS hT (by marks) (by marks)) ((hX.ext hu₂.toExt).settle.append hY)
    (.value hx)

theorem comma_eval {c e : C.exp} {t' : Ctypes.type} {u t : C.typ} {v x : Val} {m m₁ m₂ : Mem} {X Y : Log}
    (hc : c.etyp = .TVoid []) (ht : Γ.names.type e.etyp = some t')
    (h₁ : Objects.eval Γ m c = some (.value v, m₁, X))
    (h₂ : Objects.eval Γ m₁ e = some (.value x, m₂, Y)) :
    Objects.eval Γ m (.mk (.EBinop .Ocomma c e u) t) =
      some (.value x, m₂, settle (X ++ []) ++ (Y ++ [])) := by
  simp only [Objects.eval, Ctx.type, hc, ht, Names.type, evalBinary, Scalars.binary, load, h₁, h₂,
    fetch, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- `x = f()` stores the value of the object after the call. -/
theorem assignment_simT {late : Bool} {a a' b : C.exp} {s t' : Ctypes.type} {u : C.typ} {t : C.typ}
    {q : Option Ctypes.type} (hΓ : CtxT w Γ Γ') (ha : fixed a) {l : Mem → Option (Out Item)}
    (hl : ∃ r r' : Option Item, (∀ m, l m = r.map fun i => (i, m, [])) ∧
      (∀ m, Objects.eval Γ' m a' = r'.map fun i => (i, m, [])) ∧ Fits (ItemRel w) r r')
    (ha' : a'.etyp = a.etyp) (hb : Result base k w Γ Γ' b)
    (hr : isResult Γ.names b) (hs : Γ.type a = some s) (ht : Γ.names.type t = some t') {tb : Ctypes.type}
    (htb : Γ.type b = some tb) :
    SimT no (Sites Γ' base k (temps Γ.names b).length) w ItemRel
      (evalBinary Γ.names.toComposites .Oassign s tb q (l w.left) fun m => eval Γ m b)
      (Objects.eval Γ' w.right (assignment Γ.names late a b a' (pass Γ.names base k b) u t)) := by
  obtain ⟨ct, i, σ, r, c, hp, hc, hct, hσ, he, hr'⟩ := hb
  have : tb = ct := Option.some.inj (htb.symm.trans hct)
  subst this
  obtain ⟨la, ra, hla, hra, hf⟩ := hl
  intro o ho
  simp only [evalBinary, Scalars.binary, hla] at ho
  obtain ⟨⟨j, _, _⟩, hl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, rfl, hj⟩ := Option.map_eq_some_iff.mp hl
  cases hj
  obtain ⟨j', rfl, hj⟩ := hf j rfl
  obtain ⟨⟨v, _, Y⟩, hv, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, hk, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [he] at hk
  obtain ⟨⟨_, _, Y₁⟩, hk, hl⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨c₀, _, X, rfl, hh⟩ := content_some hk
  cases hh; cases hl
  obtain ⟨⟨_, _, X'⟩, hc', u₁, hu, rfl, rfl, hX, hm, hcopy, v', rfl⟩ := hr' _ rfl
  rw [use_copy hcopy] at hv; cases hv
  obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨z, hz, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨_, _, Z⟩, hZ, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  obtain ⟨z', hz', hzz⟩ := cast_fits (u₁.rel_ptr hm POfs.zero) _ _ _ hz
  rw [← hj.type] at hz'
  obtain ⟨⟨x', _, Z'⟩, hZ', u₂, hu₂, rfl, rfl, hZZ, hxx⟩ := store_sim (hu.toExt.item hj) hzz _ hZ
  have hs : Γ.names.type a'.etyp = some s := by rw [ha']; exact hs
  have inner : Objects.eval Γ' u₁.right
      (.mk (.EBinop .Oassign a' (.mk (.EVar (site base i)) b.etyp) u) t) =
      some (.value x', u₂.right, span .read σ POfs.zero (Γ.names.toComposites.size tb) ++ Z') := by
    simp only [Objects.eval, hs, ← hΓ.names, Ctx.type, mk_etyp, hct, hra, site, hσ,
      evalBinary, Scalars.binary, rvalue, load, use_copy hcopy, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      fetch_copy hcopy, List.nil_append, Option.pure_def, apart, List.all_nil, hz', hZ', guard, if_true]
    rfl
  have outer : Objects.eval Γ' w.right (assignment Γ.names late a b a' (pass Γ.names base k b) u t) =
      some (.value x', u₂.right, settle (X' ++ []) ++
        ((span .read σ POfs.zero (Γ.names.toComposites.size tb) ++ Z') ++ [])) := by
    simp only [assignment, hr, ha, Bool.true_or, Bool.and_self, hp]
    exact comma_eval hc (by simpa only [mk_etyp, ← hΓ.names] using ht) hc' inner
  refine ⟨_, outer, u₂, (hu.weaken (fun _ h => h) (by marks)).trans (.of hu₂), rfl, rfl, ?_,
    .value hxx⟩
  simp only [List.append_nil, List.nil_append, ← List.append_assoc]
  exact ((hX.complete.append (.span hm ..)).ext (.of hu₂)).append (.of hZZ)

/-- `*p = f()` finds the place after the call, if the call has no conflict with it. -/
theorem late_simT {late : Bool} {a a' b : C.exp} {s t' : Ctypes.type} {u : C.typ} {t : C.typ}
    {q : Option Ctypes.type} (hΓ : CtxT w Γ Γ') (hφ : ∃ calm, LocalOracle Γ'.call calm) {l : Mem → Option (Out Item)}
    (hl : SimT no no w ItemRel (l w.left) (Objects.eval Γ' w.right a')) (hread : reading a')
    (ha' : a'.etyp = a.etyp) (hb : ∀ w' X, Into no X w w' → Result base k w' Γ Γ' b)
    (hr : isResult Γ.names b) (ha : fixed a = true ∨ late = true ∧ computed a = true)
    (hs : Γ.type a = some s) (ht : Γ.names.type t = some t') {tb : Ctypes.type} (htb : Γ.type b = some tb) :
    SimT no (Sites Γ' base k (temps Γ.names b).length) w ItemRel
      (evalBinary Γ.names.toComposites .Oassign s tb q (l w.left) fun m => eval Γ m b)
      (Objects.eval Γ' w.right (assignment Γ.names late a b a' (pass Γ.names base k b) u t)) := by
  intro o ho
  simp only [evalBinary, Scalars.binary] at ho
  obtain ⟨⟨j, _, X₀⟩, hl₀, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨j', m₀', X₀'⟩, hl₀', w₁, hw₁, rfl, h₀, hX₀, hj⟩ := hl _ hl₀
  dsimp only at h₀
  subst h₀
  obtain ⟨hsame, -⟩ := eval_looks a' hread _ _ _ _ hl₀'
  obtain ⟨ct, i, σ, r, c, hp, hc, hct, hσ, he, hr'⟩ := hb w₁ X₀ hw₁
  have : tb = ct := Option.some.inj (htb.symm.trans hct)
  subst this
  obtain ⟨⟨v, _, Y⟩, hv, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, hk, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [he] at hk
  obtain ⟨⟨_, _, Y₁⟩, hk, hl⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨c₀, _, X, rfl, hh⟩ := content_some hk
  cases hh; cases hl
  obtain ⟨⟨_, _, X'⟩, hc', u₁, hu, rfl, rfl, hX, hm, hcopy, v', rfl⟩ := hr' _ rfl
  rw [use_copy hcopy] at hv; cases hv
  obtain ⟨_, hg, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨z, hz, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨_, _, Z⟩, hZ, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  have hap : apart X₀ X := by
    have : apart X₀ (X ++ span .read c₀ POfs.zero (Γ.names.toComposites.size tb) ++ []) = true := by
      cases hn : apart X₀ (X ++ span .read c₀ POfs.zero (Γ.names.toComposites.size tb) ++ []) with
      | true => rfl
      | false => rw [List.append_nil] at hn; simp [guard, hn] at hg
    simp only [apart, List.append_nil, List.all_append, List.all_eq_true, Bool.and_eq_true] at this ⊢
    exact fun x hx => (this x hx).1
  have hap' := (hX₀.ext hu.toExt).apart hX hap
  rw [hsame] at hc'
  obtain ⟨calm, hφ⟩ := hφ
  obtain ⟨-, -, hrest, -⟩ := eval_local hφ c _ _ _ _ hc'
  obtain ⟨-, hreads, hlate⟩ := eval_later hφ hread hl₀' (hrest _ (Pos.le_refl _)) (fun b o ⟨lo, hi, h, _⟩ => by
    rw [← hsame]
    rcases hX₀.cover _ h with ⟨a, -, ha⟩ | ⟨_, _, _, _, _, h⟩
    · cases ha with
      | bytes hb => exact w₁.inj.mi_mappedblocks _ _ _ hb
    · exact h.elim) hap'
  obtain ⟨z', hz', hzz⟩ := cast_fits (u₁.rel_ptr hm POfs.zero) _ _ _ hz
  rw [← hj.type] at hz'
  obtain ⟨⟨x', _, Z'⟩, hZ', u₂, hu₂, rfl, rfl, hZZ, hxx⟩ := store_sim (hu.toExt.item hj) hzz _ hZ
  have hs : Γ.names.type a'.etyp = some s := by rw [ha']; exact hs
  have clear : ∀ {A B : Log}, A.all isRead → B.all isRead → apart A B := by
    intro A B hA hB
    refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_
    have h₁ := List.all_eq_true.mp hA x hx
    have h₂ := List.all_eq_true.mp hB y hy
    cases x with
    | event => cases h₁
    | bytes k => cases y with
      | event => cases h₂
      | bytes k' => cases k <;> cases k' <;> first | (cases h₁; done) | (cases h₂; done) | simp [Access.clash]
  have quietly : ∀ {A : Log}, A.all isRead → effects A = [] := by
    intro A hA
    refine List.filter_eq_nil_iff.mpr fun x hx => ?_
    have h₁ := List.all_eq_true.mp hA x hx
    cases x with
    | event => cases h₁
    | bytes k => cases k <;> first | (cases h₁; done) | simp
  have inner : Objects.eval Γ' u₁.right
      (.mk (.EBinop .Oassign a' (.mk (.EVar (site base i)) b.etyp) u) t) =
      some (.value x', u₂.right, X₀' ++ span .read σ POfs.zero (Γ.names.toComposites.size tb) ++ Z') := by
    simp only [Objects.eval, hs, ← hΓ.names, Ctx.type, mk_etyp, hct, hlate, site, hσ,
      evalBinary, Scalars.binary, rvalue, load, use_copy hcopy, Option.bind_eq_bind, Option.bind_some,
      fetch_copy hcopy, List.nil_append, Option.pure_def, clear hreads (span_reads _ _ _), hz', hZ', guard, if_true,
      quietly (show (X₀' ++ span .read σ POfs.zero (Γ.names.toComposites.size tb)).all isRead by
        rw [List.all_append, hreads]; rfl), show ∀ Z, apart [] Z = true from fun _ => rfl]
  have outer : Objects.eval Γ' w.right (assignment Γ.names late a b a' (pass Γ.names base k b) u t) =
      some (.value x', u₂.right, settle (X' ++ []) ++
        ((X₀' ++ span .read σ POfs.zero (Γ.names.toComposites.size tb) ++ Z') ++ [])) := by
    have : (isResult Γ.names b && (fixed a || (late && computed a))) = true := by
      rcases ha with h | ⟨h, h'⟩ <;> simp [*]
    simp only [assignment, this, hp]
    exact comma_eval hc (by simpa only [mk_etyp, ← hΓ.names] using ht) hc' inner
  refine ⟨_, outer, u₂, (((hw₁.weaken (fun _ h => h.elim) (.refl _)).then hu (fun _ h => h) (fun _ h => h)
    (by marks) (by marks))).trans (.of hu₂), rfl, rfl, ?_, .value hxx⟩
  have total := ((hX₀.ext (hu.toExt.trans (.of hu₂))).append
    ((hX.complete.append (.span hm .read POfs.zero (Γ.names.toComposites.size tb))).ext (.of hu₂))).append
      (LogSub.of (E := no) hZZ)
  simp only [List.append_nil] at total ⊢
  refine total.order (fun a ha => ?_) ?_
  · simp only [List.mem_append] at ha ⊢; grind
  · simp only [events_append, events_reads hreads, List.nil_append]
    simp

theorem leaf_simT (hΓ : CtxT w Γ Γ') : ∀ (e : C.exp), (match e with
      | .mk (.EConst _) _ | .mk (.ESizeof _) _ | .mk (.EAlignof _) _ | .mk (.EVar _) _ => True
      | _ => False) →
    SimT no S w ItemRel (Objects.eval Γ w.left e) (Objects.eval Γ' w.right e)
  | .mk (.EConst c) _, _ => by
      have hl : ∀ c, SimT no S w ItemRel
          (do return (.place (← Γ.layout.literal c) POfs.zero, w.left, []))
          (do return (.place (← Γ'.layout.literal c) POfs.zero, w.right, [])) := fun c =>
        Fits.bind (r := w.maps) (fun b hb => hΓ.literal c b hb) fun _ _ hb =>
          SimT.done .refl .nil (.place hb)
      cases c with
      | CInt n k _ =>
          simp only [Objects.eval]
          refine SimT.done .refl .nil (.value ?_)
          unfold Scalars.literal
          split <;> constructor
      | CEnum _ n =>
          simp only [Objects.eval]
          refine SimT.done .refl .nil (.value ?_)
          unfold Scalars.literal
          split <;> constructor
      | CFloat f k =>
          simp only [Objects.eval]
          exact Fits.step fun v hv => SimT.done .refl .nil (.value (real_rel hv))
      | _ => simp only [Objects.eval]; exact hl _
  | .mk (.ESizeof t) _, _ => by
      simp only [Objects.eval, hΓ.names]
      exact Fits.step fun _ _ => SimT.done .refl .nil (.value (.inject_long _))
  | .mk (.EAlignof t) _, _ => by
      simp only [Objects.eval, hΓ.names]
      exact Fits.step fun _ _ => SimT.done .refl .nil (.value (.inject_long _))
  | .mk (.EVar id) _, _ => by
      simp only [Objects.eval]
      exact (show Fits w.maps _ _ from hΓ.find id.stamp).bind fun _ _ hb =>
        SimT.done .refl .nil (.place hb)

theorem evalArgs_length : ∀ {as : List C.exp} {ts : List Ctypes.type} {m : Mem} {o},
    evalArgs Γ m as ts = some o → as.length = ts.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp only [evalArgs] at h; contradiction
  | a :: as, t :: ts, m, o, h => by
      simp only [evalArgs] at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.length_cons, evalArgs_length h]

theorem fill_args {f : Option (Out Item)} {args : Mem → List Ctypes.type → Option (Out (List Val))}
    {o : Out Block} (h : fill K φ t s f args = some o) :
    ∃ p ts r cc m x, Cop.classify_fun t = .fun_case_f (p :: ts) r cc ∧ args m ts = some x := by
  obtain ⟨⟨v, m, X⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases v with
  | Vptr b o =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i p ts r cc hc
      obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨p, ts, r, cc, m, x, hc, hx⟩
    · contradiction
  | _ => contradiction

theorem ready_site {ty : C.typ} (h : Ready w Γ' base k [ty]) : ∃ ct σ, Γ'.names.type ty = some ct ∧
    Γ'.slots.lookup (base + k) = some (σ, Γ'.names.size ct) ∧ ∀ c d, w.map c ≠ some (σ, d) := by
  obtain ⟨ct, σ, h₁, h₂⟩ := h.sited.1
  exact ⟨ct, σ, h₁, h₂, h.vacant σ ⟨k, _, Nat.le_refl _, by simp, h₂, rfl⟩⟩

/-- A call with the address of an object for its result. -/
theorem withResult_simT {ct : Ctypes.type} {i : Nat} {σ : Block} {ty : C.typ} {f f' : C.exp}
    {as as' : List C.exp} (hΓ : CtxT w Γ Γ') (hs : result t = some ct) (hct : Γ.names.type ty = some ct)
    (hσ : Γ'.slots.lookup (base + i) = some (σ, Γ.names.size ct)) (hv : ∀ c d, w.map c ≠ some (σ, d))
    (hft : Γ'.type f' = some t) (hlen : as'.length = as.length)
    (hf : SimT no S w ItemRel (eval Γ w.left f) (Objects.eval Γ' w.right f'))
    (ha : ∀ ts, NextT no S T w ListRel (evalArgs Γ · as ts) (Objects.evalArgs Γ' · as' ts))
    (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b) (hS' : ¬ S σ) (hT' : ¬ T σ) (hU : U σ) :
    SimT no U w (Stored σ ct)
      (fill Γ.names.toComposites Γ.call t ct (eval Γ w.left f) fun m ts => evalArgs Γ m as ts)
      (Objects.eval Γ' w.right (withResult base i ty f' as')) := by
  obtain ⟨hcopy, a, ts, r, cc, hc⟩ := result_type hs
  intro o ho
  obtain ⟨p, ts', r', cc', m, x, hc', hx⟩ := fill_args ho
  rw [hc] at hc'; cases hc'
  have hl : as'.length = ts.length := hlen.trans (evalArgs_length hx)
  have hfind : Γ'.find (base + i) = some σ := by simp only [Ctx.find, hσ]
  have hus : ∀ x : C.exp, Γ'.further t (x :: as') = some [] := by
    intro x
    simp only [Ctx.further, hc]
    split
    · rw [List.drop_of_length_le (by simp [hl])]; rfl
    · rfl
  simp only [withResult, Objects.eval, hft, hus, Option.bind_eq_bind, Option.bind_some, ← hΓ.names,
    List.append_nil]
  refine fill_simT hΓ.call hf ha hS hT ?_ hcopy hv (hΓ.valid _ _ hσ)
    (hΓ.own _ _ hσ) hS' hT' hU o ho
  intro p ts' r' cc' hc' m
  rw [hc] at hc'; cases hc'
  simp only [Objects.evalArgs, Ctx.type, mk_etyp, ← hΓ.names, Names.type, hct, Objects.eval, site, hfind,
    evalUnary, converted, operand, isBool, load_value, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

end LCC.Cparser.CSemantics.Objects.Temp
