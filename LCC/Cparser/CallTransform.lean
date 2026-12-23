/-
  Translation validation for units of int functions with calls. Every
  function is compared by its symbolic body and its frame. The comparison
  runs neither program.
-/
import LCC.Cparser.CallSource
import LCC.Cparser.CallTarget

namespace LCC.Cparser.CSemantics.Calls.Proof
open Loops (Flow)
open LoopProof (State Exit put project Live Includes Matches Ready)

/-! ## Frames -/

def stamps (ps : List (C.ident × C.typ)) : List Nat := ps.map fun p => p.1.stamp

def bindState (σ : State) : List Nat → List Int32 → State
  | i :: is, v :: vs => bindState (put σ i v) is vs
  | _, _ => σ

/-- Binding succeeds only with matching arity. It has a determined effect
    on the visible values. -/
theorem bindParams_read {ps : List (C.ident × C.typ)} {vs : List Int32} {ρ τ : Store}
    (h : bindParams ρ ps vs = some τ) :
    vs.length = ps.length ∧ read τ = bindState (read ρ) (stamps ps) vs := by
  fun_induction bindParams ρ ps vs with
  | case1 => cases h; exact ⟨rfl, rfl⟩
  | case2 ρ id ps v vs ih =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hl, hr⟩ := ih h
    refine ⟨by simp [hl], ?_⟩
    rw [hr, LoopProof.read_write]
    rfl
  | case3 => contradiction

def Unbound (ρ : Store) (is : List Nat) : Prop := ∀ i ∈ is, ρ.lookup i = none

theorem Unbound.push {ρ : Store} {i : Nat} {is : List Nat} (h : Unbound ρ (i :: is))
    (hn : i ∉ is) (v : Option Int32) : Unbound ((i, v) :: ρ) is := by
  intro j hj
  have hne : (j == i) = false := by
    simp only [beq_eq_false_iff_ne]
    rintro rfl
    exact hn hj
  simp only [List.lookup_cons, hne]
  exact h j (List.mem_cons_of_mem _ hj)

theorem Live.keep {ids : List Nat} {ρ : Store} (h : Live ids ρ) (i : Nat) (v : Option Int32) :
    Live (i :: ids) ((i, v) :: ρ) := by
  intro j hj
  simp only [List.lookup_cons]
  cases hc : j == i
  · refine h j ((List.mem_cons.mp hj).resolve_left ?_)
    rintro rfl
    simp at hc
  · rfl

/-- Well-typed parameters with fresh, distinct stamps bind any argument
    list of the right length. -/
theorem bindParams_total {ps : List (C.ident × C.typ)} {vs : List Int32} {ρ : Store}
    {js ids : List Nat} (ht : ps.all intParam) (hl : vs.length = ps.length)
    (hd : (stamps ps ++ js).Nodup) (hf : Unbound ρ (stamps ps ++ js)) (hi : Live ids ρ) :
    ∃ τ, bindParams ρ ps vs = some τ ∧ Unbound τ js ∧
      Live ((stamps ps).reverse ++ ids) τ := by
  induction ps generalizing vs ρ ids with
  | nil =>
    cases vs with
    | nil => exact ⟨ρ, by simp [bindParams], hf, hi⟩
    | cons => contradiction
  | cons p ps ih =>
    rcases p with ⟨id, ty⟩
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [List.all_cons, Bool.and_eq_true] at ht
      have hty : ty = intTy := by
        have h := ht.1
        unfold intParam at h
        split at h
        · rename_i he; cases he; rfl
        · contradiction
      subst hty
      have hd' := List.nodup_cons.mp hd
      obtain ⟨τ, h₁, h₂, h₃⟩ := ih ht.2 (Nat.succ.inj hl) hd'.2
        (hf.push hd'.1 (some v)) (Live.keep hi id.stamp (some v))
      refine ⟨τ, ?_, h₂, ?_⟩
      · rw [bindParams, hf id.stamp (List.mem_cons_self ..)]
        exact h₁
      · simpa [stamps] using h₃

def localStamps (ds : List C.decl) : List Nat := ds.map fun d => d.id.stamp

theorem slot_enter {ρ : Store} {d : C.decl} (h : slotOk d) (hf : ρ.lookup d.id.stamp = none) :
    enterLocal ρ d = some ((d.id.stamp, none) :: ρ) := by
  rcases d with ⟨sto, id, ty, init⟩
  unfold slotOk declOk at h
  rw [Bool.and_eq_true] at h
  cases init with
  | some => exact absurd h.1 (by simp)
  | none =>
    have h := h.2
    split at h
    · rename_i he
      cases he
      simp only [C.decl.id] at hf
      simp only [enterLocal, C.decl.init, Option.isNone_none, if_true, CSemantics.declare, hf]
      rfl
    · rename_i he; cases he
    · contradiction

theorem locals_total {ds : List C.decl} {ρ : Store} {ids : List Nat} (ht : ds.all slotOk)
    (hd : (localStamps ds).Nodup) (hf : Unbound ρ (localStamps ds)) (hi : Live ids ρ) :
    ∃ τ, ds.foldlM enterLocal ρ = some τ ∧ Live ((localStamps ds).reverse ++ ids) τ := by
  induction ds generalizing ρ ids with
  | nil => exact ⟨ρ, rfl, hi⟩
  | cons d ds ih =>
    rw [List.all_cons, Bool.and_eq_true] at ht
    have hd' := List.nodup_cons.mp hd
    obtain ⟨τ, h₁, h₂⟩ := ih ht.2 hd'.2 (hf.push hd'.1 none) (Live.keep hi d.id.stamp none)
    refine ⟨τ, ?_, by simpa [localStamps] using h₂⟩
    rw [List.foldlM_cons, slot_enter ht.1 (hf _ (List.mem_cons_self ..))]
    exact h₁

/-- All slots of an activation, by stamp. -/
def slots (f : C.fundef) : List Nat := stamps f.fd_params ++ localStamps f.fd_locals

def frameOk (f : C.fundef) : Bool :=
  header f && f.fd_params.all intParam && f.fd_locals.all slotOk && decide (slots f).Nodup

theorem enter_total {f : C.fundef} {vs : List Int32} (h : frameOk f)
    (hl : vs.length = f.fd_params.length) :
    ∃ τ, enter f vs = some τ ∧ read τ = bindState (read []) (stamps f.fd_params) vs ∧
      Live (slots f) τ := by
  simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hh, hp⟩, hs⟩, hd⟩ := h
  obtain ⟨ρ, h₁, h₂, h₃⟩ := bindParams_total (ρ := []) (ids := []) hp hl hd
    (fun _ _ => rfl) (fun _ hx => by cases hx)
  obtain ⟨τ, h₄, h₅⟩ := locals_total hs (List.nodup_append.mp hd).2.1 h₂ h₃
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [enter, hh]
    exact Option.bind_eq_some_iff.mpr ⟨(), rfl, Option.bind_eq_some_iff.mpr ⟨ρ, h₁, h₄⟩⟩
  · rw [LoopProof.locals_read h₄, (bindParams_read h₁).2]
  · intro i hi
    refine h₅ i ?_
    rcases List.mem_append.mp hi with hi | hi <;> simp [hi]

theorem enter_read {f : C.fundef} {vs : List Int32} {ρ : Store} (h : enter f vs = some ρ) :
    vs.length = f.fd_params.length ∧
      read ρ = bindState (read []) (stamps f.fd_params) vs := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨σ, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hl, hr⟩ := bindParams_read hs
  exact ⟨hl, by rw [LoopProof.locals_read h, hr]⟩

/-! ## Functions and units -/

/-- `g` is `f` after hoisting, up to names. Names, attributes and the
    header of `f` need no separate test, since entering `f` checks them. -/
def validateFun (f g : C.fundef) : Bool :=
  frameOk g && stamps f.fd_params == stamps g.fd_params &&
    target (slots g) g.fd_body && (lower f.fd_body).same (lower g.fd_body)

def validateFuns : Funs → Funs → Bool
  | [], [] => true
  | (i, f) :: E, (j, g) :: E' => i == j && validateFun f g && validateFuns E E'
  | _, _ => false

/-- Both units have the same functions in the same order. -/
def validate (p q : C.program) : Bool :=
  validateFuns (functions p) (functions q) &&
    match findMain p, findMain q with
    | some [f], some [g] => validateFun f g
    | _, _ => false

theorem function_sim {φ ψ : Oracle} (hφ : φ.Le ψ) {f g : C.fundef} (hc : validateFun f g)
    {n m : Nat} (hm : extra f.fd_body + n ≤ m) {vs : List Int32} {v : Int32}
    (h : runFun φ n f vs = some v) : runFun ψ m g vs = some v := by
  simp only [validateFun, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hf, hp⟩, ht⟩, hs⟩ := hc
  obtain ⟨ρ, hρ, h⟩ := runFun_iff.mp h
  obtain ⟨hl, hr⟩ := enter_read hρ
  have hl' : vs.length = g.fd_params.length := by
    have := congrArg List.length hp
    simp only [stamps, List.length_map] at this
    omega
  obtain ⟨τ, hτ, hr', hv⟩ := enter_total hf hl'
  have hi : Includes (read ρ) (read τ) := by
    rw [hr, hr', hp]
    exact .refl _
  obtain ⟨z, hz, he⟩ := source_sim hφ hi h
  cases hz
  rw [Code.same_eq hs] at he
  obtain ⟨o, ho, hq, _⟩ := target_realizes ht hv (he m hm)
  cases o <;> try contradiction
  cases hq
  exact runFun_iff.mpr ⟨τ, hτ, ho⟩

/-- The largest allowance of any body, for a common bound on all calls. -/
def slack : Funs → Nat
  | [] => 0
  | (_, f) :: E => max (extra f.fd_body) (slack E)

theorem lookup_sim {E E' : Funs} (hc : validateFuns E E') {i : Nat} {f : C.fundef}
    (h : E.lookup i = some f) :
    ∃ g, E'.lookup i = some g ∧ validateFun f g ∧ extra f.fd_body ≤ slack E := by
  fun_induction validateFuns E E' with
  | case1 => contradiction
  | case2 j a E k b E' ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, hx⟩, hs⟩ := hc
    rw [List.lookup_cons] at h ⊢
    cases he : i == j <;> simp only [he] at h ⊢
    · obtain ⟨g, hg, hv, hle⟩ := ih hs h
      exact ⟨g, hg, hv, Nat.le_trans hle (Nat.le_max_right _ _)⟩
    · cases h
      exact ⟨b, rfl, hx, Nat.le_max_left _ _⟩
  | case3 => contradiction

/-- Every call that returns before the passes returns the same int after
    them, recursion included. -/
theorem call_sim {E E' : Funs} (hc : validateFuns E E') (n : Nat) :
    (call E n).Le (call E' (slack E + n)) := by
  induction n with
  | zero => intro _ _ _ h; contradiction
  | succ n ih =>
    intro i vs v h
    rw [call_succ] at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g, hg, hx, hle⟩ := lookup_sim hc hf
    rw [Nat.add_succ, call_succ, hg]
    exact function_sim ih hx (by omega) h

/-- A budget for the transformed unit. The allowance depends on nesting of
    blocks in the source text, not on its run. -/
def targetFuel (p : C.program) (n : Nat) : Nat :=
  max (slack (functions p)) (match findMain p with | some [f] => extra f.fd_body | _ => 0) + n

theorem validate_bound {p q : C.program} (hc : validate p q) {n : Nat} {r : Int32}
    (h : runProgram n p = some r) : ∀ m ≥ targetFuel p n, runProgram m q = some r := by
  intro m hm
  obtain ⟨f, hf, h⟩ := runProgram_iff.mp h
  simp only [validate, Bool.and_eq_true, hf] at hc
  obtain ⟨hs, hc⟩ := hc
  split at hc
  · rename_i f' g he hg
    cases he
    simp only [targetFuel, hf] at hm
    have hle : (call (functions p) n).Le (call (functions q) m) :=
      (call_sim hs n).trans (call_mono _ (by omega))
    exact runProgram_iff.mpr ⟨g, hg, function_sim hle hc (by omega) h⟩
  · contradiction

theorem validate_returns {p q : C.program} (hc : validate p q) {r : Int32} (h : Returns p r) :
    Returns q r := by
  obtain ⟨n, h⟩ := h
  exact ⟨_, validate_bound hc h _ (Nat.le_refl _)⟩

theorem validate_derives {p q : C.program} (hc : validate p q) {r : Int32} (h : Derives p r) :
    Derives q r := derives_iff.mpr (validate_returns hc (derives_iff.mp h))

end LCC.Cparser.CSemantics.Calls.Proof
