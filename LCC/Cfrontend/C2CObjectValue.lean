/-
  A full expression of the typed program, converted by C2C, in the program
  that runs. If its typed evaluation has a value, then every execution, in
  any evaluation order, reaches the related value in a memory that is
  related to the typed one.
-/
import LCC.Cfrontend.C2CObjectMove
import LCC.Cfrontend.C2CObjectDen
import LCC.Cparser.ObjectBuiltin

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local World Room join events_append
open Mem (valid_block)

variable [ExternalCalls]

/-- Every call with a typed result, in any world, enters a function of the
    program and returns the related result, after the same events. `Λ'` and
    `code'` are the typed program in the blocks of the running one. -/
def Calls (ge : genv) (r : Int32 × Trace) (X : Model) (N : Names) (Λ' : Layout)
    (code' : Block → Option Callee) (n : Nat) : Prop :=
  ∀ (w : World) (Λ : Layout) (code : Block → Option Callee) (b b' : Block) (t : Ctypes.type)
    (vs vs' : List Val) (v : Val) (m₁ : Mem) (Z : Log),
    Global Λ' code' w Λ code → w.maps b b' → ListRel w vs vs' →
    callWith X N Λ code n b t vs w.left = some (v, m₁, Z) →
    ∃ fd, Genv.find_funct ge.genv_genv (.Vptr b' POfs.zero) = some fd ∧ type_of_fundef fd = t ∧
      ∀ k O, call_cont k = k →
        (∀ (u : World) (v' : Val), w ≤ u → u.left = m₁ → u.rel v v' →
          Runs ge r (O ++ events Z) (.Returnstate v' k u.right)) →
        Runs ge r O (.Callstate fd vs' k w.right)

/-- What the converted tree means by a name. -/
def Finds (ge : genv) (e : env) (a : Ident) (t : Ctypes.type) (b : Block) : Prop :=
  PTree.get a e = some (b, t) ∨ PTree.get a e = none ∧ Genv.find_symbol ge.genv_genv a = some b

/-- `malloc` and `free` have a meaning in CompCert's memory. -/
def allocating (name : String) : Bool := name == "malloc" || name == "free"

/-- The functions that CompCert knows by name. -/
def special (name : String) : Bool :=
  allocating name || builtinNames.contains name || (standard_builtin_table.map (·.1)).contains name ||
    (platform_builtin_table.map (·.1)).contains name

/-- What C2C makes of the declaration of a function that is not defined. -/
def extern (name : String) (sg : Signature) : ExternalFunction :=
  if name == "malloc" then .EF_malloc else if name == "free" then .EF_free else
  if special name then .EF_builtin name sg else .EF_external name sg

/-- The meaning of an external function depends on its arguments and not on
    the types that its declaration gives them. Builtin functions may differ. -/
def Plain (X : Model) : Prop := ∀ name sg sg' vs m, special name = false → sg.sig_res = sg'.sig_res →
  X name sg vs m = X name sg' vs m

/-- The atom `a` belongs to an import with one parameter of the types `us`
    for each argument. It has the name of the declared function `i`. -/
def Imports (N : Names) (Λ' : Layout) (code' : Block → Option Callee) (P : Block → Prop) (i : Nat)
    (us : List Ctypes.type) (u : Ctypes.type) : Prop :=
  ∀ b, Λ'.symbol i = some b → ∃ name t ts r cc cc' j t' b', special name = false ∧ code' b = some (.external name t) ∧
    N.type t = some (.Tfunction ts r cc) ∧ Λ'.symbol j = some b' ∧ code' b' = some (.external name t') ∧
    N.type t' = some u ∧ u = .Tfunction us r cc' ∧ P b'

/-- The type of `__builtin_fabs`. -/
def absoluteType : Ctypes.type := .Tfunction [.Tfloat .F64 noattr] (.Tfloat .F64 noattr) cc_default

/-- `__builtin_fabs` clears the sign and does nothing else. -/
def Absolute (X : Model) : Prop := ∀ {vs m v m₁ Z},
  X "__builtin_fabs" (signature_of_type [.Tfloat .F64 noattr] (.Tfloat .F64 noattr) cc_default) vs m = some (v, m₁, Z) →
    (∀ x, vs = [.Vfloat x] → v = .Vfloat x.abs) ∧ m₁ = m ∧ events Z = []

/-- An activation of the program and its typed context in the same blocks. -/
structure Setting (ge : genv) (r : Int32 × Trace) (X : Model) (K : Scope) (Λ' : Layout)
    (code' : Block → Option Callee) (n : Nat) (Γ' : Ctx) (e : env) : Prop where
  names : K.names = Γ'.names
  env : K.names.env = ge.genv_cenv
  still : Realizes.Still ge
  flat : Flat code'
  natural : X.Natural
  local_ : X.Local ⟨true, false⟩
  name : ∀ {id : C.ident} {t a b}, K.name id t = some a → Γ'.find id.stamp = some b → Finds ge e a t b
  literal : ∀ {c t a b}, K.literal c = some a → Γ'.layout.literal c = some b → Finds ge e a t b
  calls : Calls ge r X K.names Λ' code' n
  variant : ∀ {id : C.ident} {us a u}, K.variant id us = some (a, u) → Plain X ∧
    (∀ {b}, Γ'.find id.stamp = some b → Λ'.symbol id.stamp = some b) ∧
    Imports K.names Λ' code' (Finds ge e a u) id.stamp us u
  absolute : ∀ {f : C.exp}, K.absolute f = true → ∃ id ty, f = .mk (.EVar id) ty ∧
    (∃ ts r cc, K.names.type ty = some (.Tfunction ts r cc)) ∧ Absolute X ∧
    (∀ {b}, Γ'.find id.stamp = some b → Λ'.symbol id.stamp = some b) ∧
    ∀ {b}, Λ'.symbol id.stamp = some b → ∃ u, code' b = some (.external "__builtin_fabs" u) ∧
      K.names.type u = some absoluteType

/-- The typed run, somewhere else in its own blocks. -/
structure Active (X : Model) (K : Scope) (Λ' : Layout) (code' : Block → Option Callee) (n : Nat) (Γ' : Ctx)
    (w : World) (Γ : Ctx) : Prop where
  rel : CtxRel w Γ Γ'
  code : ∃ code, Global Λ' code' w Γ.layout code ∧ Γ.call = callWith X K.names Γ.layout code n

variable {ge : genv} {r : Int32 × Trace} {X : Model} {K : Scope} {Λ' : Layout} {code' : Block → Option Callee}
  {n : Nat} {Γ Γ' : Ctx} {e : env} {w u : World} {m₁ : Mem} {Z : Log}

omit [ExternalCalls] in
theorem Active.mono (hw : w ≤ u) (h : Active X K Λ' code' n Γ' w Γ) : Active X K Λ' code' n Γ' u Γ :=
  ⟨h.rel.mono hw, let ⟨c, hg, hc⟩ := h.code; ⟨c, hg.mono hw, hc⟩⟩

/-- The site of a full expression that starts in the world `w` and ends in
    the typed memory `M`. The number `k` is below the offsets of its log. -/
def site (ge : genv) (e : env) (w : World) (Γ : Ctx) (M : Mem) (k : Int) : Site where
  base := M
  mark := k
  env := Γ.names.env
  find a t b := ∃ b', w.map b = some (b', 0) ∧ Finds ge e a t b'
  call b t vs σ v σ' X W T := ∃ (u : World) (vs₀ : List Val) (L₁ : Mem) (Z : Log), w ≤ u ∧
    Grows u.left L₁ ∧ Grows L₁ M ∧ ListRel u vs vs₀ ∧ Γ.call b t vs u.left = some (v, L₁, Z) ∧
    (∀ c i, valid_block u.left c → Touches Z c i → σ c i = contents u.left c i) ∧
    σ' = merge (Wr u.left L₁ Z) (contents L₁) σ ∧ X = Rd u.left L₁ Z ∧ W = Wr u.left L₁ Z ∧ T = events Z

variable {M : Mem} {k : Int}

omit [ExternalCalls] in
theorem site_local (hk : k < 0) : Local (site ge e w Γ M k) := by
  refine ⟨hk, ?_, ?_, ?_⟩
  · rintro b t vs σ v σ' X W T ⟨u, vs₀, L₁, Z, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ c i h
    exact h.imp_left fun h => ⟨h.1, .inr h.2⟩
  · rintro b t vs σ v σ' X W T ⟨u, vs₀, L₁, Z, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ c i h
    exact if_neg h
  · rintro b t vs σ v σ' X W T ⟨u, vs₀, L₁, Z, h₁, h₂, h₃, h₄, h₅, h₆, rfl, rfl, rfl, rfl⟩ τ ht
    refine ⟨u, vs₀, L₁, Z, h₁, h₂, h₃, h₄, h₅, fun c i hv hr => ?_, merge_twice .., rfl, rfl, rfl⟩
    rw [ht c i (.inl ⟨hv, hr⟩)]
    exact h₆ c i hv hr

/-- Memories that the evaluation reaches. -/
def Met (w : World) (m : Mem) : Prop := ∃ u : World, w ≤ u ∧ u.left = m

/-- Arguments whose pointers are to blocks that exist. -/
def Closed (w : World) (m : Mem) (vs : List Val) : Prop :=
  ∃ (u : World) (vs₀ : List Val), w ≤ u ∧ u.left = m ∧ ListRel u vs vs₀

omit [ExternalCalls] in
/-- What a local computation leaves of the old memory. -/
theorem local_past {α : Type} {c : Mem → Option (Out α)} {a : α} {m : Mem}
    {calm : Calm} (hc : Cparser.CSemantics.Objects.Local c calm) (hs : calm.same = true)
    (h : c m = some (a, m₁, Z)) : Past m m₁ Z :=
  let ⟨_, _, hframe, hsame, _⟩ := hc _ _ _ _ h
  let hf := (hframe _ (Pos.le_refl _)).frame (hsame hs) (Pos.le_refl _)
  ⟨⟨hf.next, hf.access⟩, hf.contents⟩

omit [ExternalCalls] in
/-- The calls of an active context are local. -/
theorem Active.oracle {calm : Calm} (hX : X.Local calm) (hp : Flat code') (A : Active X K Λ' code' n Γ' w Γ) :
    LocalOracle Γ.call calm := by
  obtain ⟨code, hg, hcall⟩ := A.code
  rw [hcall]
  exact callWith_local hX (hg.flat hp) n

variable (T : Setting ge r X K Λ' code' n Γ' e)
include T

theorem site_serves (hk : k < 0) (A : Active X K Λ' code' n Γ' w Γ) :
    Serves (site ge e w Γ M k) K Γ (Met w) (Closed w) where
  eval := by
    rintro m a i m₁ Z ⟨u, hu, rfl⟩ h
    obtain ⟨_, _, v, hv, hl, _⟩ := eval_sim a u Γ Γ' (A.rel.mono hu) _ h
    exact ⟨v, w.le_trans hu hv, hl.symm⟩
  args := by
    rintro m es ts vs m₁ Z ⟨u, hu, rfl⟩ h
    obtain ⟨⟨vs₀, _, _⟩, _, v, hv, hl, _, _, hvs⟩ := evalArgs_sim es ts u Γ Γ' (A.rel.mono hu) _ h
    exact ⟨⟨v, w.le_trans hu hv, hl.symm⟩, v, vs₀, w.le_trans hu hv, hl.symm, hvs⟩
  unseen := by
    rintro m m₁ m₂ X' Y t a v ⟨u, hu, rfl⟩ hp h hap
    exact unseen_of (c' := fun m => rvalue _ t (eval Γ' m a)) (rvalue_local (eval_local (A.oracle T.local_ T.flat) a)) hp h hap fun z hz =>
      rvalue_sim (eval_sim a z Γ Γ' (A.rel.mono (w.le_trans hu hz)))
  unseenArgs := by
    rintro m m₁ m₂ X' Y es ts vs ⟨u, hu, rfl⟩ hp h hap
    exact unseen_of (c' := fun m => evalArgs Γ' m es ts) (evalArgs_local (A.oracle T.local_ T.flat) es ts) hp h hap fun z hz =>
      evalArgs_sim es ts z Γ Γ' (A.rel.mono (w.le_trans hu hz))
  local_ := site_local hk
  names := T.names.trans A.rel.names.symm
  env := rfl
  name hid hf :=
    let ⟨b', hb, hm⟩ := A.rel.find _ _ hf
    ⟨b', hm, T.name hid hb⟩
  literal hc hf :=
    let ⟨b', hb, hm⟩ := A.rel.layout.literal _ _ hf
    ⟨b', hm, T.literal hc hb⟩
  call := by
    rintro b t vs m v m₁ Z ⟨u, vs₀, hu, rfl, hvs⟩ hc
    have hp := local_past (A.oracle T.local_ T.flat b t vs) rfl hc
    refine ⟨hp.grows, hp.same, fun hM _ σ hσ => ⟨_, _, _, ⟨u, vs₀, m₁, Z, hu, hp.grows, hM, hvs, hc,
      fun c i hv _ => hσ c i hv, rfl, rfl, rfl, rfl⟩, fun c i hv => ?_, fun _ _ h => h, fun _ _ h => h⟩⟩
    unfold merge
    split
    · rfl
    · rename_i h
      by_cases hc : valid_block u.left c
      · rw [hσ c i hc]
        exact (hp.same c i hc fun hw => h (.inl ⟨hc, hw⟩)).symm
      · exact (h (.inr ⟨hc, hv⟩)).elim
  variant := by
    rintro id us a u t b vs m v m₁ Z hk hb hc
    obtain ⟨code, hg, hcall⟩ := A.code
    obtain ⟨hX, hglobal, himp⟩ := T.variant hk
    obtain ⟨b₁, hb₁, hm₁⟩ := A.rel.find _ _ hb
    obtain ⟨name, t₀, ts, r, cc, cc', j, t', b', hn, h₁, h₂, h₃, h₄, h₅, rfl, h₆⟩ := himp b₁ (hglobal hb₁)
    obtain ⟨b₂, hs₂, hm₂, hc₂⟩ := hg.back j b' _ h₃ h₄
    refine ⟨b₂, r, cc', ⟨b', hm₂, h₆⟩, rfl, ?_⟩
    rw [hcall] at hc ⊢
    cases n with
    | zero => simp only [callWith] at hc; contradiction
    | succ n =>
      simp only [callWith] at hc ⊢
      obtain ⟨c, hf, hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨b₃, hm₃, hf⟩ := hg.code b c hf
      cases hm₁.symm.trans hm₃
      cases h₁.symm.trans hf
      dsimp only at hc
      obtain ⟨_, ht, hc⟩ := Option.bind_eq_some_iff.mp hc
      have ht : K.names.type t₀ = some t := by simpa [guard] using ht
      rw [h₂] at ht; cases ht
      simp only [hc₂, h₅, Option.bind_eq_bind, Option.bind_some, guard, beq_self_eq_true, if_true]
      dsimp only at hc
      rw [← hc]
      exact hX _ _ _ _ _ hn rfl
  absolute := by
    intro f hf
    obtain ⟨id, ty, rfl, ht, hX, hglobal, himp⟩ := T.absolute hf
    refine ⟨id, ty, rfl, by rw [A.rel.names, ← T.names]; exact ht, fun {b t vs m v m₁ Z} hb hc => ?_⟩
    obtain ⟨code, hg, hcall⟩ := A.code
    obtain ⟨b₁, hb₁, hm₁⟩ := A.rel.find _ _ hb
    obtain ⟨t₀, h₁, h₂⟩ := himp (hglobal hb₁)
    rw [hcall] at hc
    cases n with
    | zero => simp only [callWith] at hc; contradiction
    | succ n =>
      simp only [callWith] at hc
      obtain ⟨c, hf, hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨b₃, hm₃, hf⟩ := hg.code b c hf
      cases hm₁.symm.trans hm₃
      cases h₁.symm.trans hf
      dsimp only at hc
      obtain ⟨_, ht, hc⟩ := Option.bind_eq_some_iff.mp hc
      have ht : K.names.type t₀ = some t := by simpa [guard] using ht
      rw [h₂] at ht; cases ht
      exact ⟨⟨_, rfl⟩, hX hc⟩

theorem site_arena (hk : k < 0) (A : Active X K Λ' code' n Γ' w Γ) : Arena (site ge e w Γ M k) w ge e r where
  env := by rw [← T.env, T.names, ← A.rel.names]; rfl
  local_ := site_local hk
  still := T.still
  find h := h
  call := by
    rintro j σ m b t vs v σ' X W T' b' vs' hm ⟨u, vs₀, L₁, Z, hu, hL, hM₁, hvs, hc, hσ, rfl, rfl, rfl, rfl⟩ hb hv
    obtain ⟨code, hg, hcall⟩ := A.code
    rw [hcall] at hc
    obtain ⟨vs₂, v₂, M₁, Z', hvs₂, hM, hZ, back⟩ := call_moved hm T.natural T.local_ rfl T.flat hu hL hM₁ hg hvs hv hb hc hσ
    have hown := hg.own (m := m) fun h => hm.right h
    have hb' : (own m).maps b' b' := if_pos (hm.valid hb)
    obtain ⟨fd, h₁, h₂, h₃⟩ := T.calls (own m) Λ' code' b' b' t vs₂ vs' v₂ M₁ Z' hown hb' hvs₂ hM
    refine ⟨fd, h₁, h₂, fun hroom k O hk next => h₃ k O hk fun z v₃ hz hzl hv₃ => ?_⟩
    obtain ⟨j', hj, hnew, hv', hm'⟩ := back z v₃ hz hzl hv₃ hroom
    rw [hZ]
    exact next j' v₃ z.right hj hnew hv' hm'

/-- A full expression with a typed value, in any evaluation order. -/
theorem expr_runs (A : Active X K Λ' code' n Γ' w Γ) {a : C.exp} {x : Side} {v : Val}
    {f : function} {κ : cont} {O : Trace} (hx : tr K a = some x) (hv : value Γ w.left a = some (v, m₁, Z))
    (next : ∀ (u : World) (v' : Val), w ≤ u → u.left = m₁ → u.rel v v' →
      Runs ge r (O ++ events Z) (.ExprState f (.Eval v' (typeof x.value)) κ e u.right)) :
    Runs ge r O (.ExprState f x.value κ e w.right) := by
  obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨k₀, hk₀, hlow⟩ := low_exists Z
  have hs := site_serves (M := m₁) (ge := ge) (e := e) T hk₀ A
  have ht : K.names.type a.etyp = some t := by rw [T.names, ← A.rel.names]; exact ht
  cases (tr_calm hx).symm.trans ht
  have hreach := Fine.load (j := w.map) (tr_fine hs a x hx w.left ⟨w, w.le_refl, rfl⟩) rfl hv
  have hk : Grows w.left m₁ := hreach.grows
  obtain ⟨σ', X, W, hd, hl, _, hW⟩ := hreach.effect (.refl m₁) hlow (contents w.left) fun _ _ _ => rfl
  refine hd.runs (site_arena T hk₀ A) (start w hk fun _ _ _ => rfl) ?_ ?_
  · intro b hb
    exact w.inj.mi_freeblocks b (hlow.new (hW b _ hb)).1
  · intro j' v' m' hj hnew hv' hm'
    have hvalid : ∀ {b c d}, j' b = some (c, d) → valid_block m₁ b := by
      intro b c d hb
      cases hw : w.map b with
      | none => exact (hlow.new (hW b _ (hnew b _ hw hb))).2
      | some y => exact hk.valid (Mem.valid_block_inject_1 (delta := y.2) hw w.inj)
    have hinj : Mem.inject j' m₁ m' := by
      refine hm'.ren.inject (fun _ _ _ _ _ hb hp => hm'.perm hb hp) ?_ ?_ (fun _ _ _ h => hm'.valid h)
        fun _ _ _ _ _ hb hp => hm'.inv hb hp
      · intro b b' o hb hp
        have := hm'.read hb hp
        rwa [hl b o (hvalid hb)] at this
      · intro b hb
        cases h : j' b with
        | none => rfl
        | some y => exact (hb (hvalid (d := y.2) h)).elim
    exact next ⟨j', m₁, m', hm'.ren, hinj⟩ v'
      ⟨fun h => hm'.incr _ _ _ h, fun h k => hm'.fresh h k, hk.valid,
        fun h => hm'.right h, fun h hp => hm'.keeps h hp⟩ rfl hv'

end LCC.Cfrontend.C2CProof.Objects
