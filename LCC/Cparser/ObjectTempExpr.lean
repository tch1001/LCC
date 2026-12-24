/-
  Expressions with structure results and their normal form. `Ready w Γ k ts`
  says that the function has objects for the results of the types `ts`, and
  that nothing stands for them on the left. `pass_sim` is the simulation.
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
  own : ∀ i s, Γ'.slots.lookup i = some s → ∀ o, 0 ≤ o → o < s.2 → perm w.right s.1 o .Cur .Freeable
  once : ∀ i j s t, Γ'.slots.lookup i = some s → Γ'.slots.lookup j = some t → s.1 = t.1 → i = j

theorem CtxT.mono (h : Ext w u) (k : CtxT w Γ Γ') : CtxT u Γ Γ' where
  names := k.names
  literal c b e := let ⟨b', h', hb⟩ := k.literal c b e; ⟨b', h', h.maps hb⟩
  call := k.call.mono h
  find i b e := let ⟨b', h', hb⟩ := k.find i b e; ⟨b', h', h.maps hb⟩
  room i s e := let ⟨b', hb, hp⟩ := k.room i s e
    ⟨b', h.maps hb, fun o h₁ h₂ => h.keeps (Mem.valid_block_inject_2 hb w.inj) (hp o h₁ h₂)⟩
  valid i s e := h.right (k.valid i s e)
  own i s e o h₁ h₂ := h.keeps (k.valid i s e) (k.own i s e o h₁ h₂)
  once := k.once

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

structure Ready (w : World) (Γ' : Ctx) (base k : Nat) (ts : List C.typ) : Prop where
  sited : Sited Γ' base k ts
  vacant : Vacant w (Sites Γ' base k ts.length)

variable {xs ys ts : List C.typ}

theorem Ready.fst (h : Ready w Γ' base k (xs ++ ys)) : Ready w Γ' base k xs :=
  ⟨(sited_append.mp h.sited).1, fun b hb => h.vacant b (hb.mono (Nat.le_refl _) (by simp) b)⟩

theorem Ready.snd (h : Ready w Γ' base k (xs ++ ys)) : Ready w Γ' base (k + xs.length) ys :=
  ⟨(sited_append.mp h.sited).2, fun b hb => h.vacant b (hb.mono (by omega) (by simp; omega) b)⟩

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
      exact h.vacant _ hb _ _ hw⟩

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
    (hp : ∀ o, 0 ≤ o → o < K.size s → perm w.right σ o .Cur .Freeable)
    (hS' : ¬ S σ) (hT' : ¬ T σ) (hU : U σ) :
    SimT no U w (Stored σ s) (fill K φ t s f as) (evalCall K ψ t f' args') := by
  have id : ∀ b, U b → U b := fun _ h => h
  refine (rvalue_simT hf).bind ?_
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
        (fun o h₁ h₂ => hw₂.keeps hσ (hp o h₁ h₂)) hU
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

@[simp] theorem assignment_etyp (a b a' b' : C.exp) (u t : C.typ) :
    (assignment N a b a' b' u t).etyp = t := by
  unfold assignment; split <;> rfl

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

/-- The member of an object. -/
def Item.member (K : Composites) (f : String) (t : Ctypes.type) : Item → Option Item
  | .place b o => Objects.member K f t b o
  | .value _ => none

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
          | some i => cases i with
            | value => rfl
            | place b o =>
              simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Item.member]
              cases Objects.member Γ.names.toComposites f t b o <;> rfl
      · simp only [Objects.eval, hr', evalUnary, hΓ.type, ← hΓ.names]
        cases Γ.type e with
        | none => rfl
        | some t => cases r' with
          | none => rfl
          | some i => cases i with
            | value => rfl
            | place b o =>
              simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Item.member]
              cases Objects.member Γ.names.toComposites f t b o <;> rfl
      · refine Fits.step fun t _ => hf.bind fun _ _ hi => ?_
        cases hi with
        | place hb => exact member_fits hb _ _ _
        | value => exact .none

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
def Result (base k : Nat) (w : World) (Γ Γ' : Ctx) (e : C.exp) : Prop :=
  ∃ ct i σ r c, pass Γ.names base k e =
      .mk (.EBinop .Ocomma c (.mk (.EVar (site base i)) e.etyp) e.etyp) e.etyp ∧
    c.etyp = .TVoid [] ∧ Γ.names.type e.etyp = some ct ∧ Γ'.find (base + i) = some σ ∧
    eval Γ w.left e = content Γ.names.toComposites ct r ∧
    SimT no (Sites Γ' base k (temps Γ.names e).length) w (Stored σ ct) r (Objects.eval Γ' w.right c)

def Passed (base k : Nat) (w : World) (Γ Γ' : Ctx) (e : C.exp) : Prop :=
  SimT no (Sites Γ' base k (temps Γ.names e).length) w ItemRel (eval Γ w.left e)
    (Objects.eval Γ' w.right (pass Γ.names base k e)) ∧
  (isResult Γ.names e → Result base k w Γ Γ' e)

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
    simp only [evalBinary, Scalars.binary, rvalue, Option.bind_eq_bind, Option.bind_some, fetch,
      Option.pure_def, hs]
    rfl
  · rw [List.append_nil]
    exact hX.complete.append (.span hb ..)

variable {α β : Type}

/-- Any two values. -/
def Any (_ : World) (_ : α) (_ : β) : Prop := True

/-- The normal form without the value of the result. -/
theorem effect_simT {e : C.exp} (hΓ : CtxT w Γ Γ') (h : Passed base k w Γ Γ' e)
    (ht : Γ.names.type e.etyp = some t) :
    ∃ t', Γ'.type (effect Γ.names e (pass Γ.names base k e)) = some t' ∧
      SimT no (Sites Γ' base k (temps Γ.names e).length) w Any
        (rvalue Γ.names.toComposites t (eval Γ w.left e))
        (rvalue Γ.names.toComposites t'
          (Objects.eval Γ' w.right (effect Γ.names e (pass Γ.names base k e)))) := by
  by_cases hr : isResult Γ.names e
  · obtain ⟨ct, i, σ, r, c, hp, hc, ht', hσ, he, hr'⟩ := h.2 hr
    rw [ht] at ht'; cases ht'
    simp only [effect, hr, if_true, hp]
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
  · simp only [effect, hr, Bool.false_eq_true, if_false]
    refine ⟨t, by simp only [Ctx.type, pass_etyp, ← hΓ.names, ht], ?_⟩
    exact (rvalue_simT h.1).mono fun _ _ ⟨u, h₁, h₂, h₃, h₄, _⟩ => ⟨u, h₁, h₂, h₃, h₄, trivial⟩

theorem comma_simT {s' t : Ctypes.type} {q q' : Option Ctypes.type} {l l' : Option (Out Item)}
    {r r' : Mem → Option (Out Item)} (hl : SimT no S w Any (rvalue K s l) (rvalue K s' l'))
    (hr : NextT no S T w ItemRel r r') (hS : ∀ b, S b → U b) (hT : ∀ b, T b → U b) :
    SimT no U w ItemRel (evalBinary K .Ocomma s t q l r) (evalBinary K .Ocomma s' t q' l' r') := by
  simp only [evalBinary, Scalars.binary]
  refine hl.bind ?_
  rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, _⟩
  refine (rvalue_simT (hr u _ hu)).bind ?_
  rintro ⟨x, _, Y⟩ ⟨x', _, Y'⟩ ⟨u₂, hu₂, rfl, rfl, hY, hx⟩
  exact SimT.done (hu.then hu₂ hS hT (by marks) (by marks)) ((hX.ext hu₂.toExt).settle.append hY)
    (.value hx)

theorem comma_eval {c e : C.exp} {t' : Ctypes.type} {u t : C.typ} {v x : Val} {m m₁ m₂ : Mem} {X Y : Log}
    (hc : c.etyp = .TVoid []) (ht : Γ.names.type e.etyp = some t')
    (h₁ : Objects.eval Γ m c = some (.value v, m₁, X))
    (h₂ : Objects.eval Γ m₁ e = some (.value x, m₂, Y)) :
    Objects.eval Γ m (.mk (.EBinop .Ocomma c e u) t) =
      some (.value x, m₂, settle (X ++ []) ++ (Y ++ [])) := by
  simp only [Objects.eval, Ctx.type, hc, ht, Names.type, evalBinary, Scalars.binary, rvalue, h₁, h₂,
    fetch, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- `x = f()` stores the value of the object after the call. -/
theorem assignment_simT {a b : C.exp} {s t' : Ctypes.type} {u : C.typ} {t : C.typ}
    {q : Option Ctypes.type} (hΓ : CtxT w Γ Γ') (ha : fixed a) (hb : Result base k w Γ Γ' b)
    (hr : isResult Γ.names b) (hs : Γ.type a = some s) (ht : Γ.names.type t = some t') {tb : Ctypes.type}
    (htb : Γ.type b = some tb) :
    SimT no (Sites Γ' base k (temps Γ.names b).length) w ItemRel
      (evalBinary Γ.names.toComposites .Oassign s tb q (eval Γ w.left a) fun m => eval Γ m b)
      (Objects.eval Γ' w.right (assignment Γ.names a b a (pass Γ.names base k b) u t)) := by
  obtain ⟨ct, i, σ, r, c, hp, hc, hct, hσ, he, hr'⟩ := hb
  have : tb = ct := Option.some.inj (htb.symm.trans hct)
  subst this
  obtain ⟨la, ra, hla, hra, hf⟩ := fixed_fits hΓ ha
  intro o ho
  simp only [evalBinary, Scalars.binary, hla] at ho
  obtain ⟨⟨j, _, _⟩, hl, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, rfl, hj⟩ := Option.map_eq_some_iff.mp hl
  cases hj
  obtain ⟨j', rfl, hj⟩ := hf j rfl
  cases hj with
  | value => cases ho
  | @place p p' o hpp =>
  obtain ⟨⟨v, _, Y⟩, hv, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨_, _, Y₁⟩, hj, hv⟩ := Option.bind_eq_some_iff.mp hv
  rw [he] at hj
  obtain ⟨c₀, _, X, rfl, hh⟩ := content_some hj
  cases hh; cases hv
  obtain ⟨⟨_, _, X'⟩, hc', u₁, hu, rfl, rfl, hX, hm, hcopy, v', rfl⟩ := hr' _ rfl
  obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨z, hz, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨⟨_, _, Z⟩, hZ, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_, _, ho⟩ := Option.bind_eq_some_iff.mp ho
  cases ho
  obtain ⟨z', hz', hzz⟩ := cast_fits (u₁.rel_ptr hm POfs.zero) _ _ _ hz
  obtain ⟨⟨_, _, Z'⟩, hZ', u₂, hu₂, rfl, rfl, hZZ, _⟩ := assign_sim (hu.toExt.maps hpp) o hzz _ hZ
  have hs : Γ.names.type a.etyp = some s := hs
  have inner : Objects.eval Γ' u₁.right
      (.mk (.EBinop .Oassign a (.mk (.EVar (site base i)) b.etyp) u) t) =
      some (.value z', u₂.right, span .read σ POfs.zero (Γ.names.toComposites.size tb) ++ Z') := by
    simp only [Objects.eval, hs, ← hΓ.names, Ctx.type, mk_etyp, hct, hra, site, hσ,
      evalBinary, Scalars.binary, rvalue, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      fetch_copy hcopy, List.nil_append, Option.pure_def, apart, List.all_nil, hz', hZ', guard, if_true]
    rfl
  have outer : Objects.eval Γ' w.right (assignment Γ.names a b a (pass Γ.names base k b) u t) =
      some (.value z', u₂.right, settle (X' ++ []) ++
        ((span .read σ POfs.zero (Γ.names.toComposites.size tb) ++ Z') ++ [])) := by
    simp only [assignment, hr, ha, Bool.and_self, hp]
    exact comma_eval hc (by simpa only [mk_etyp, ← hΓ.names] using ht) hc' inner
  refine ⟨_, outer, u₂, (hu.weaken (fun _ h => h) (by marks)).trans (.of hu₂), rfl, rfl, ?_,
    .value (u₁.rel_mono hu₂ hzz)⟩
  simp only [List.append_nil, List.nil_append, ← List.append_assoc]
  exact ((hX.complete.append (.span hm ..)).ext (.of hu₂)).append (.of hZZ)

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
    (fun o h₁ h₂ => hΓ.own _ _ hσ o h₁ h₂) hS' hT' hU o ho
  intro p ts' r' cc' hc' m
  rw [hc] at hc'; cases hc'
  simp only [Objects.evalArgs, Ctx.type, mk_etyp, ← hΓ.names, Names.type, hct, Objects.eval, site, hfind,
    evalUnary, converted, rvalue, fetch, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rfl

/-! ## The simulation of expressions -/

/-- A step of the left side only. -/
theorem Fits.step' {α β γ : Type _} {r : β → γ → Prop} {x : Option α} {f : α → Option β} {y : Option γ}
    (k : ∀ a, x = some a → Fits r (f a) y) : Fits r (x >>= f) y := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
  exact k a ha c hc

mutual
/-- An expression and its normal form. -/
theorem pass_sim : ∀ (e : C.exp) (k : Nat) (w : World) (Γ Γ' : Ctx), CtxT w Γ Γ' →
    Ready w Γ' base k (temps Γ.names e) → (∃ t, Γ.type e = some t) → Passed base k w Γ Γ' e
  | .mk (.EConst c) t, k, w, Γ, Γ', h, _, _ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.ESizeof _) _, k, w, Γ, Γ', h, _, _ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.EAlignof _) _, k, w, Γ, Γ', h, _, _ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.EVar _) _, k, w, Γ, Γ', h, _, _ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [eval, pass]; exact leaf_simT h _ trivial
  | .mk (.ECompound _ _) _, k, w, Γ, Γ', h, hR, _ => by
      simp only [temps] at hR
      obtain ⟨ct, _, hc, _⟩ := ready_site hR
      simp [unsized, Names.type] at hc
  | .mk (.EUnop op e) _, k, w, Γ, Γ', h, hR, _ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [temps] at hR ⊢
      simp only [eval, pass, Objects.eval, ← h.names, Ctx.type, pass_etyp]
      exact Fits.step fun t ht => evalUnary_simT op (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩).1
  | .mk (.ECast u e) _, k, w, Γ, Γ', h, hR, _ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [temps] at hR ⊢
      simp only [eval, pass, Objects.eval, ← h.names, Ctx.type, pass_etyp]
      refine Fits.step fun t ht => Fits.step fun _ _ =>
        (converted_simT (pass_sim e k w Γ Γ' h hR ⟨t, ht⟩).1).bind ?_
      rintro ⟨v, _, X⟩ ⟨v', _, X'⟩ ⟨u, hu, rfl, rfl, hX, hv⟩
      exact SimT.done hu hX (.value hv)
  | .mk (.EConditional c a b) u, k, w, Γ, Γ', h, hR, _ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [temps] at hR ⊢
      simp only [eval, pass, Objects.eval, ← h.names, Ctx.type, pass_etyp]
      refine Fits.step fun s hs => Fits.step fun t ht => Fits.step fun t' ht' => Fits.step fun _ _ => ?_
      have hb := hR.fst
      have ha := hR.snd.fst
      have hc := hR.snd.snd
      refine evalConditional_simT (pass_sim c _ w Γ Γ' h hc ⟨s, hs⟩).1
        (fun w' X hw => (pass_sim a _ w' Γ Γ' (h.mono hw.toExt)
          (ha.later h hw (Sites.apart h (.inr (Nat.le_refl _)))) ⟨t, ht⟩).1)
        (fun w' X hw => (pass_sim b _ w' Γ Γ' (h.mono hw.toExt)
          (hb.later h hw (Sites.apart h (.inr (by omega)))) ⟨t', ht'⟩).1) ?_ ?_ fst_sites
      · exact fun b hb => snd_sites b (snd_sites b hb)
      · exact fun b hb => snd_sites b (fst_sites b hb)
  | .mk (.EBinop op a b u) t, k, w, Γ, Γ', h, hR, ⟨t', ht'⟩ => by
      refine ⟨?_, fun h => by simp [isResult] at h⟩
      simp only [temps] at hR ⊢
      have hb := hR.fst
      have ha := hR.snd
      have next : ∀ tb, Γ.type b = some tb →
          NextT no (Sites Γ' base (k + (temps Γ.names b).length) (temps Γ.names a).length)
            (Sites Γ' base k (temps Γ.names b).length) w ItemRel (fun m => eval Γ m b)
            (fun m => Objects.eval Γ' m (pass Γ.names base k b)) := fun tb htb w' X hw =>
        (pass_sim b _ w' Γ Γ' (h.mono hw.toExt)
          (hb.later h hw (Sites.apart h (.inr (Nat.le_refl _)))) ⟨tb, htb⟩).1
      have plain : ∀ op, SimT no (Sites Γ' base k (temps Γ.names b ++ temps Γ.names a).length) w ItemRel
          (eval Γ w.left (.mk (.EBinop op a b u) t))
          (Objects.eval Γ' w.right (.mk (.EBinop op (pass Γ.names base (k + (temps Γ.names b).length) a)
            (pass Γ.names base k b) u) t)) := by
        intro op
        simp only [eval, Objects.eval, ← h.names, Ctx.type, pass_etyp]
        exact Fits.step fun ta hta => Fits.step fun tb htb => evalBinary_simT op
          (pass_sim a _ w Γ Γ' h ha ⟨ta, hta⟩).1 (next tb htb) snd_sites fst_sites
      simp only [pass]
      split
      · by_cases hr : (isResult Γ.names b && fixed a) = true
        · simp only [Bool.and_eq_true] at hr
          obtain ⟨hp, hta⟩ := fixed_pass (N := Γ.names) (base := base) (k + (temps Γ.names b).length) hr.2
          simp only [eval]
          refine Fits.step' fun s hs => Fits.step' fun tb htb => ?_
          rw [hp, hta, List.append_nil]
          exact assignment_simT h hr.2 ((pass_sim b k w Γ Γ' h hb ⟨tb, htb⟩).2 hr.1) hr.1 hs ht' htb
        · have : assignment Γ.names a b (pass Γ.names base (k + (temps Γ.names b).length) a)
              (pass Γ.names base k b) u t = .mk (.EBinop .Oassign
                (pass Γ.names base (k + (temps Γ.names b).length) a) (pass Γ.names base k b) u) t := by
            simp only [assignment, hr]
          rw [this]
          exact plain _
      · simp only [eval]
        refine Fits.step' fun s hs => Fits.step' fun tb htb => ?_
        obtain ⟨s', hs', hl⟩ := effect_simT h (pass_sim a _ w Γ Γ' h ha ⟨s, hs⟩) hs
        have hb' : Γ'.type (pass Γ.names base k b) = some tb := by
          simpa only [Ctx.type, ← h.names, pass_etyp] using htb
        simp only [Objects.eval, hs', hb', ← h.names, Option.bind_eq_bind, Option.bind_some]
        exact comma_simT hl (next tb htb) snd_sites fst_sites
      · exact plain _
  | .mk (.ECall f as) ty, k, w, Γ, Γ', h, hR, _ => by
      simp only [temps] at hR
      have hf := hR.fst
      have ha := hR.snd.fst
      have hs := hR.snd.snd
      have nextArgs : ∀ ts, NextT no (Sites Γ' base k (temps Γ.names f).length)
          (Sites Γ' base (k + (temps Γ.names f).length) (tempsList Γ.names as).length) w ListRel
          (evalArgs Γ · as ts)
          (Objects.evalArgs Γ' · (passList Γ.names base (k + (temps Γ.names f).length) as) ts) :=
        fun ts w' X hw => passList_sim as ts _ w' Γ Γ' (h.mono hw.toExt)
          (ha.later h hw (Sites.apart h (.inl (Nat.le_refl _))))
      by_cases hr : isResult Γ.names (.mk (.ECall f as) ty)
      · have hres : Result base k w Γ Γ' (.mk (.ECall f as) ty) := by
          have hr' := hr
          simp only [isResult] at hr'
          obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hr'
          obtain ⟨t, ht, hts⟩ := Option.bind_eq_some_iff.mp hs'
          simp only [hr, if_true] at hs hR ⊢
          obtain ⟨ct, σ, hct, hσ, hv⟩ := ready_site hs
          rw [← h.names] at hct hσ
          refine ⟨ct, k + (temps Γ.names f).length + (tempsList Γ.names as).length, σ,
            if ct = s then fill Γ.names.toComposites Γ.call t ct (eval Γ w.left f)
              fun m ts => evalArgs Γ m as ts else none,
            withResult base (k + (temps Γ.names f).length + (tempsList Γ.names as).length) ty
              (pass Γ.names base k f) (passList Γ.names base (k + (temps Γ.names f).length) as),
            by simp only [pass, hr, if_true, mk_etyp], rfl, hct, by simp only [Ctx.find, hσ], ?_, ?_⟩
          · simp only [eval, show Γ.type f = _ from ht, hts, hct, Option.bind_eq_bind, Option.bind_some]
            by_cases hcs : ct = s
            · subst hcs; simp [guard]
            · simp [guard, hcs]; rfl
          · split
            · rename_i hcs; subst hcs
              simp only [temps, hr, if_true]
              have hlen := congrArg List.length
                (passList_etyp (N := Γ.names) (base := base) (k + (temps Γ.names f).length) as)
              simp only [List.length_map] at hlen
              have hself : Sites Γ' base (k + (temps Γ.names f).length + (tempsList Γ.names as).length) 1 σ :=
                ⟨_, _, Nat.le_refl _, by omega, hσ, rfl⟩
              refine withResult_simT h hts hct hσ hv
                (by simpa only [Ctx.type, ← h.names, pass_etyp] using ht) hlen
                (pass_sim f k w Γ Γ' h hf ⟨t, ht⟩).1 nextArgs fst_sites
                (fun b hb => snd_sites b (fst_sites b hb))
                (fun hb => Sites.apart h (.inl (by omega)) σ hb hself)
                (fun hb => Sites.apart h (.inl (by omega)) σ hb hself)
                (hself.mono (by omega) (by simp; omega) σ)
            · exact .none
        exact ⟨hres.sim h, fun _ => hres⟩
      · refine ⟨?_, fun h => absurd h hr⟩
        simp only [pass, temps, hr, Bool.false_eq_true, if_false, List.append_nil]
        simp only [eval, Objects.eval, ← h.names, Ctx.type, pass_etyp]
        refine Fits.step fun t ht => ?_
        have hn : result t = none := by
          simp only [isResult, ht, Option.bind_some, Bool.not_eq_true, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none] at hr
          exact hr
        have hus : Γ'.further t (passList Γ.names base (k + (temps Γ.names f).length) as) =
            Γ.further t as := by
          simp only [further_types, passList_etyp, h.names]
        simp only [hn, hus]
        exact Fits.step fun us _ => evalCall_simT h.call (pass_sim f k w Γ Γ' h hf ⟨t, ht⟩).1
          (fun ts => nextArgs (ts ++ us)) fst_sites snd_sites

theorem passList_sim : ∀ (as : List C.exp) (ts : List Ctypes.type) (k : Nat) (w : World)
    (Γ Γ' : Ctx), CtxT w Γ Γ' → Ready w Γ' base k (tempsList Γ.names as) →
      SimT no (Sites Γ' base k (tempsList Γ.names as).length) w ListRel (evalArgs Γ w.left as ts)
        (Objects.evalArgs Γ' w.right (passList Γ.names base k as) ts)
  | [], [], _, w, _, _, _, _ => by
      simp only [evalArgs, Objects.evalArgs, passList]; exact SimT.done .refl .nil .nil
  | [], _ :: _, _, _, _, _, _, _ => by simp only [evalArgs]; exact .none
  | _ :: _, [], _, _, _, _, _, _ => by simp only [evalArgs]; exact .none
  | a :: as, t :: ts, k, w, Γ, Γ', h, hR => by
      simp only [tempsList] at hR ⊢
      simp only [evalArgs, Objects.evalArgs, passList, ← h.names, Ctx.type, pass_etyp]
      exact Fits.step fun s hs => evalMore_simT
        (converted_simT (pass_sim a _ w Γ Γ' h hR.snd ⟨s, hs⟩).1)
        (fun w' X hw => passList_sim as ts _ w' Γ Γ' (h.mono hw.toExt)
          (hR.fst.later h hw (Sites.apart h (.inr (Nat.le_refl _))))) snd_sites fst_sites
end

end LCC.Cparser.CSemantics.Objects.Temp
