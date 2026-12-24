/-
  Calls of converted functions over objects. An activation runs like the
  typed one when the calls that it makes do. An external function does what
  its model says. Induction on the depth of the typed evaluation gives
  every call its result and its events, from every memory and in every
  evaluation order.
-/
import LCC.Cparser.ObjectHeap
import LCC.Cfrontend.C2CObjectFrame
import LCC.Cfrontend.C2CObjectQuiet

namespace LCC.Cfrontend.C2CProof.Objects
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Objects hiding Local World Room join After events_append
open Cparser.CSemantics.Scalars (holds Target)
open Mem (valid_block perm)

/-! ## Declarations -/

theorem vars_types {T : Table} : ∀ {ps : List (C.ident × C.typ)} {xs : Vars},
    T.vars ps = some xs → ps.mapM (fun p => T.names.type p.2) = some (xs.map fun x => calm x.2.2) ∧
      ∀ live, sizes T.names live ps = some (xs.map fun x => (x.1, T.names.size x.2.2, live))
  | [], _, h => by cases h; exact ⟨rfl, fun _ => rfl⟩
  | p :: ps, _, h => by
      simp only [Table.vars, List.mapM_cons] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a, _, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨t, ht, hx⟩ := Option.bind_eq_some_iff.mp hx
      cases h; cases hx
      obtain ⟨h₁, h₂⟩ := vars_types (T := T) (ps := ps) hxs
      have ht := Names.ctype_iff ht
      refine ⟨by rw [List.mapM_cons, h₁, ht]; rfl, fun live => ?_⟩
      have h₂ := h₂ live
      simp only [sizes] at h₂ ⊢
      rw [List.mapM_cons, h₂, ht]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons, Composites.size, calm_sizeof]

theorem params_types {N : Names} : ∀ {ps : List (C.ident × C.typ)} {ts : List Ctypes.type},
    ps.mapM (fun p => N.type p.2) = some ts → N.params ps = some ts
  | [], _, h => by cases h; simp [Names.params]
  | (i, t) :: ps, _, h => by
      rw [List.mapM_cons] at h
      obtain ⟨t', ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [Names.params, params_types hts, ht]; rfl

/-- The same for the parameters of a function. -/
theorem params_calm {T : Table} {ps : List (C.ident × C.typ)} {xs : Vars} (h : T.vars ps = some xs)
    (hc : ∀ x ∈ xs, calm x.2.2 = x.2.2) : ps.mapM (fun p => T.names.type p.2) = some (xs.map (·.2.2)) := by
  rw [(vars_types h).1, List.map_congr_left hc]

/-- The parts of a converted function. -/
theorem trFun_inv {T : Table} {f : C.fundef} {f' : function} (h : trFun T f = some f') :
    nested f.fd_body = [] ∧ ∃ xs ys, (T.vars f.fd_params = some xs ∧ ∀ x ∈ xs, calm x.2.2 = x.2.2) ∧
      T.vars (f.fd_locals.map fun d => (d.id, d.ty)) = some ys ∧
      ((xs ++ ys).map (·.2.1)).Nodup ∧ T.names.type f.fd_ret = some f'.fn_return ∧
      trS (T.scope (xs ++ ys)) f.fd_body = some f'.fn_body ∧
      f'.fn_callconv = convention f ∧ f'.fn_params = xs.map (·.2) ∧ f'.fn_vars = ys.map (·.2) := by
  unfold trFun at h
  obtain ⟨_, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ys, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h₄, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, h₅, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, h₆, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hc : xs.all (fun x => calm x.2.2 = x.2.2) = true := by
    by_contra hn
    rw [guard, if_neg hn] at hc; cases hc
  exact ⟨by simpa [guard] using h₁, xs, ys, ⟨h₂, fun x hx => of_decide_eq_true (List.all_eq_true.mp hc x hx)⟩, h₃, by simpa [guard] using h₄, h₅, h₆, rfl, rfl, rfl⟩

theorem trFun_type {T : Table} {f : C.fundef} {f' : function} (h : trFun T f = some f') :
    funType T.names f = some (type_of_fundef (.Internal f')) := by
  obtain ⟨_, xs, ys, hx, _, _, hr, _, hcc, hp, _⟩ := trFun_inv h
  rw [funType_eq, params_types (params_calm hx.1 hx.2), hr]
  change some (Ctypes.type.Tfunction _ _ _) = some (Ctypes.type.Tfunction _ _ _)
  rw [hcc, hp]
  congr 2
  simp [type_of_params]

/-! ## Jumps -/

section
variable [ExternalCalls] {A : Act} {s : C.stmt} {t : statement} {k : cont} {n : Nat}

omit [ExternalCalls] in
theorem call_cont_size : ∀ k, is_call_cont k ∨ sizeOf (call_cont k) < sizeOf k
  | .Kstop | .Kcall .. => .inl trivial
  | .Kdo k => .inr (by simp only [call_cont, cont.Kdo.sizeOf_spec]; omega)
  | .Kseq _ k | .Kifthenelse _ _ k | .Kwhile1 _ _ k | .Kwhile2 _ _ k | .Kdowhile1 _ _ k
  | .Kdowhile2 _ _ k | .Kfor2 _ _ _ k | .Kfor3 _ _ _ k | .Kfor4 _ _ _ k | .Kswitch1 _ k
  | .Kswitch2 k | .Kreturn k => .inr (by
      have h : sizeOf (call_cont k) ≤ sizeOf k := by
        rcases call_cont_size k with h | h
        · cases k <;> first | exact Nat.le_refl _ | cases h
        · exact Nat.le_of_lt h
      simp only [call_cont]
      first
        | (rw [cont.Kseq.sizeOf_spec]; omega) | (rw [cont.Kifthenelse.sizeOf_spec]; omega)
        | (rw [cont.Kwhile1.sizeOf_spec]; omega) | (rw [cont.Kwhile2.sizeOf_spec]; omega)
        | (rw [cont.Kdowhile1.sizeOf_spec]; omega) | (rw [cont.Kdowhile2.sizeOf_spec]; omega)
        | (rw [cont.Kfor2.sizeOf_spec]; omega) | (rw [cont.Kfor3.sizeOf_spec]; omega)
        | (rw [cont.Kfor4.sizeOf_spec]; omega) | (rw [cont.Kswitch1.sizeOf_spec]; omega)
        | (rw [cont.Kswitch2.sizeOf_spec]; omega) | (rw [cont.Kreturn.sizeOf_spec]; omega))

omit [ExternalCalls] in
theorem call_cont_is {k : cont} (h : call_cont k = k) : is_call_cont k :=
  (call_cont_size k).resolve_right (by rw [h]; exact Nat.lt_irrefl _)

/-- The jumps of an activation. The typed evaluator follows them from the
    top of the body, and so does Csem from any place in it. A void function
    may also fall off its end. -/
theorem finish_exits (ok : A.Ok) (hs : Jumps A s t) (hbody : A.f.fn_body = t)
    (hk : call_cont k = k) {v : Val} {m₃ : Mem} :
    ∀ N o m X Y O, finish A.R (fun l m => resume A.Γ A.R n (.label l) m s) N (o, m, X) =
      some (v, m₃, Y) → Leaves A k v m₃ (O ++ events Y) → Ending A k o m (O ++ events X) := by
  have normal : ∀ {N m X Y O}, finish A.R (fun l m => resume A.Γ A.R n (.label l) m s) N
      (.normal, m, X) = some (v, m₃, Y) → Leaves A k v m₃ (O ++ events Y) →
        Ending A k .normal m (O ++ events X) := by
    intro N m X Y O h leaves u hu hl
    have h : (if A.R == .Tvoid then some (Val.Vundef, m, X) else none) = some (v, m₃, Y) := by
      cases N <;> exact h
    split at h
    · cases h
      obtain ⟨m', hm'⟩ := ok.free hu
      have hc : is_call_cont k := call_cont_is hk
      have := leaves u .Vundef m' hu hl (.val_inject_undef _) hm'
      rw [hk] at this
      exact Runs.of_statement (.step_skip_call _ _ _ _ _ hc hm') (by
        intro t z hz; cases hz <;> simp_all [is_call_cont]) this
    · contradiction
  intro N
  induction N with
  | zero =>
    intro o m X Y O h leaves
    cases o with
    | normal => exact normal h leaves
    | returned v => simp only [finish] at h; cases h; exact leaves
    | _ => simp only [finish] at h; contradiction
  | succ N ih =>
    intro o m X Y O h leaves
    cases o with
    | normal => exact normal h leaves
    | returned v => simp only [finish] at h; cases h; exact leaves
    | jumped l =>
      simp only [finish] at h
      obtain ⟨⟨o', m₁, Z⟩, ho', h₁⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨V, h₂, rfl⟩ := after_inv h₁
      intro u i k' hu hl hi hk'
      subst hl
      obtain ⟨q, k'', hf, _, go⟩ := hs.found l i k hi (resume_has ho')
      have hfind : find_label i A.f.fn_body (call_cont k') = some (q, k'') := by
        rw [hbody, hk', hk]; exact hf
      rw [events_append, ← List.append_assoc] at leaves
      exact Runs.of_statement (.step_goto _ _ _ _ _ _ _ hfind) (by only)
        (go n u o' m₁ Z _ hu ho' (ih o' m₁ Z V _ h₂ leaves))
    | _ => simp only [finish] at h; contradiction
end

/-! ## Activations -/

/-- What the program has in block `b` for a function of the unit. -/
inductive Found (T : Table) (ge : genv) (b : Block) : Callee → Prop where
  | defined {f : C.fundef} {f' : function} (translated : trFun T f = some f')
      (code : Genv.find_funct_ptr ge.genv_genv b = some (.Internal f')) : Found T ge b (.defined f)
  | external {name : String} {u : C.typ} {ts : List Ctypes.type} {t : Ctypes.type}
      {cc : CallingConvention} (type : T.names.type u = some (.Tfunction ts t cc))
      (code : Genv.find_funct_ptr ge.genv_genv b =
        some (.External (extern name (signature_of_type ts t cc)) ts t cc)) :
      Found T ge b (.external name u)

/-- The converted unit in a global environment, with the typed one in the
    same blocks. -/
structure Linked (T : Table) (ge : genv) (Λ' : Layout) (code' : Block → Option Callee) : Prop where
  env : ge.genv_cenv = T.names.env
  still : Realizes.Still ge
  atom : ∀ {a b i}, T.atom a = some i → T.atom b = some i → a = b
  symbol : ∀ {i a b}, T.global i = some a → Λ'.symbol i = some b →
    Genv.find_symbol ge.genv_genv a = some b
  literal : ∀ {c a b}, T.literal c = some a → Λ'.literal c = some b →
    Genv.find_symbol ge.genv_genv a = some b
  code : ∀ {b c}, code' b = some c → Found T ge b c
  variant : ∀ {i us x}, T.variant i us = some x → Imports T.names Λ' code'
    (fun b => Genv.find_symbol ge.genv_genv x.atom = some b) i us x.fn
  absolute : ∀ i ∈ T.absolutes, ∀ {b}, Λ'.symbol i = some b →
    ∃ u, code' b = some (.external "__builtin_fabs" u) ∧ T.names.type u = some absoluteType

variable {T : Table} {ge : genv} {Λ Λ' : Layout} {code code' : Block → Option Callee}

theorem Linked.flat (L : Linked T ge Λ' code') : Flat code' := fun _ _ hf => by
  cases L.code hf with
  | defined h _ => exact (trFun_inv h).1

/-- What is asked of the meaning of external functions. It respects related
    memories, it touches only what its log says, and where it has a value the
    external calls of the program have exactly this effect. -/
structure AgreesAs [ExternalCalls] (X : Model) (calm : Calm) : Prop where
  natural : X.Natural
  local_ : X.Local calm
  calls : ∀ {name : String} {sg : Signature} {vs : List Val} {m m' : Mem} {v : Val} {Z : Log},
    X name sg vs m = some (v, m', Z) → ∀ (ge : Senv.T) (t : Trace) (v₁ : Val) (m₁ : Mem),
      external_call (extern name sg) ge vs m t v₁ m₁ ↔ t = events Z ∧ v₁ = v ∧ m₁ = m'

/-- The same for functions that leave no memory allocated. -/
abbrev Agrees [ExternalCalls] (X : Model) : Prop := AgreesAs X {}

theorem AgreesAs.absolute [ExternalCalls] {X : Model} {calm : Calm} (h : AgreesAs X calm) (ge : Senv.T) : Absolute X := by
  intro vs m v m₁ Z hX
  have := (h.calls hX ge _ _ _).mpr ⟨rfl, rfl, rfl⟩
  have hs : extern "__builtin_fabs" (signature_of_type [.Tfloat .F64 noattr] (.Tfloat .F64 noattr) cc_default) =
      .EF_builtin "__builtin_fabs" (standard_builtin_sig .BI_fabs) := rfl
  rw [hs] at this
  have hl : lookup_builtin_function "__builtin_fabs" (standard_builtin_sig .BI_fabs) =
      some (.BI_standard .BI_fabs) := rfl
  simp only [external_call, builtin_or_external_sem, hl] at this
  generalize ht : events Z = t at this
  cases this with
  | intro _ _ hw =>
    refine ⟨?_, rfl, rfl⟩
    rcases vs with _ | ⟨x, _ | ⟨_, _⟩⟩
    · cases hw
    · cases x <;> cases hw <;> first | exact .inl rfl | exact .inr ⟨_, rfl, rfl⟩
    · cases hw

/-- CompCert asks external functions for results of the type in the signature. -/
theorem AgreesAs.sound [ExternalCalls] {X : Model} {calm : Calm} (h : AgreesAs X calm) (ge : Senv.T) : ResultsTyped X := by
  intro name sg vs m m' n Z hX
  have := external_call_well_typed_gen _ _ _ _ _ _ _ ((h.calls hX ge _ _ _).mpr ⟨rfl, rfl, rfl⟩)
  unfold extern at this
  split at this
  · cases this
  · split at this
    · cases this
    · split at this <;> exact this

/-- The imports of a table for calls with arguments beyond the parameters
    ask for a model that does not look at declared types. -/
def Suits (T : Table) (X : Model) : Prop := T.variants = [] ∨ Plain X

theorem Suits.plain {T : Table} {X : Model} (h : Suits T X) {i : Nat} {us : List Ctypes.type} {x : Variant}
    (hx : T.variant i us = some x) : Plain X :=
  h.resolve_left fun h => by rw [Table.variant, h] at hx; contradiction

theorem Agrees.none [ExternalCalls] : Agrees Model.none :=
  ⟨.none, fun _ _ _ _ _ _ _ h => (by cases h), fun h => (by cases h)⟩

theorem AgreesAs.none [ExternalCalls] : AgreesAs Model.none {} := Agrees.none

/-- Where a library gives a value to a function that CompCert evaluates by
    itself, it is the value that CompCert has. A library does not change the
    memory, so it has nothing for `malloc` and `free`. -/
structure Honest (L : Library) : Prop where
  known : ∀ (name : String) (sg : Signature) (f : builtin_function),
    lookup_builtin_function name sg = some f → ∀ (vs : List Val) (m m' : Mem) (v : Val) (Z : Log),
      L.model name sg vs m = some (v, m', Z) → builtin_function_sem f vs = some v ∧ m' = m ∧ Z = []
  memory : ∀ (name : String) (sg : Signature) (as : List Arg), allocating name → L name sg as = .fail

theorem allocating_iff {name : String} : allocating name ↔ name = "malloc" ∨ name = "free" := by
  simp [allocating]

theorem Honest.builtins (L : Library) (h : ∀ name sg as, allocating name → L name sg as = .fail := by
    intro name sg as h; rcases LCC.Cfrontend.C2CProof.Objects.allocating_iff.mp h with rfl | rfl <;> rfl) : Honest L.builtins where
  known _ _ _ hf _ _ _ _ _ h := Library.builtins_known hf h
  memory name sg as hn := by
    have := h name sg as hn
    rcases allocating_iff.mp hn with rfl | rfl <;> exact this

/-- The names of builtin functions. -/
theorem special_of_known {name : String} {sg : Signature} {f : builtin_function}
    (h : lookup_builtin_function name sg = some f) : special name := by
  have look : ∀ {A : Type} (s : A → Signature) (l : List (String × A)) (b : A),
      lookup_builtin s name sg l = some b → (l.map (·.1)).contains name := by
    intro A s l b
    induction l with
    | nil => intro h; cases h
    | cons x l ih =>
      obtain ⟨n, c⟩ := x
      intro h
      unfold lookup_builtin at h
      split at h
      · rename_i hn; simp [hn.1]
      · have := ih h
        simp only [List.map_cons, List.contains_cons, this, Bool.or_true]
  unfold lookup_builtin_function at h
  unfold special
  split at h
  · rename_i b hb
    simp only [look _ _ _ hb, Bool.or_true, Bool.true_or]
  · split at h
    · rename_i b hb
      simp only [look _ _ _ hb, Bool.or_true]
    · cases h

/-- A library that leaves these functions alone. -/
theorem Honest.of_fail {L : Library} (h : ∀ name sg as, special name → L name sg as = .fail) : Honest L := by
  refine ⟨fun name sg f hf vs m m' v Z hm => ?_, fun name sg as hn => h name sg as (by simp [special, hn])⟩
  obtain ⟨as, a, Y, _, hr, _⟩ := Library.model_iff.mp hm
  rw [h name sg as (special_of_known hf)] at hr
  cases hr

/-- The external calls that come with a library. -/
theorem Agrees.library (L : Library) (hL : Honest L) : @Agrees L.calls L.model := by
  letI := L.calls
  refine ⟨L.natural, L.local, fun {name sg _ _ _ _ _} h ge t v₁ m₁ => ?_⟩
  have other : ¬ allocating name := fun hn => by
    obtain ⟨as, a, Y, _, hr, _⟩ := Library.model_iff.mp h
    rw [hL.memory _ _ _ hn] at hr
    cases hr
  rw [allocating_iff, not_or] at other
  unfold extern
  rw [if_neg (by simpa using other.1), if_neg (by simpa using other.2)]
  split
  · cases hf : lookup_builtin_function name sg with
    | some f =>
      obtain ⟨hv, rfl, rfl⟩ := hL.known _ _ _ hf _ _ _ _ _ h
      simp only [external_call, builtin_or_external_sem, hf]
      constructor
      · intro hs
        cases hs with
        | intro _ _ hw => exact ⟨rfl, Option.some.inj (hw.symm.trans hv), rfl⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact .intro _ _ _ hv
    | none =>
      simp only [external_call, builtin_or_external_sem, hf]
      exact known h (ge := ge)
  · exact known h (ge := ge)
where
  known {name : String} {sg : Signature} {vs : List Val} {m m' : Mem} {v : Val} {Z : Log}
      (h : L.model name sg vs m = some (v, m', Z)) {ge : Senv.T} {t : Trace} {v₁ : Val} {m₁ : Mem} :
      L.sem name sg ge vs m t v₁ m₁ ↔ t = events Z ∧ v₁ = v ∧ m₁ = m' := by
    refine ⟨?_, ?_⟩
    · rintro ⟨Z', h', rfl⟩
      rw [h] at h'; cases h'
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨_, h, rfl⟩

theorem AgreesAs.library (L : Library) (hL : Honest L) : @AgreesAs L.calls L.model {} := Agrees.library L hL

/-- The same with all builtin functions. -/
theorem Agrees.builtins (L : Library) (h : ∀ name sg as, allocating name → L name sg as = .fail := by
    intro name sg as h; rcases LCC.Cfrontend.C2CProof.Objects.allocating_iff.mp h with rfl | rfl <;> rfl) :
    @Agrees L.builtins.calls L.builtins.model :=
  .library _ (.builtins L h)

theorem heap_free_events {X : Model} {sg : Signature} {vs : List Val} {m m' : Mem} {v : Val} {Z : Log}
    (h : heap X "free" sg vs m = some (v, m', Z)) : events Z = [] := by
  simp only [heap, show ("free" == "malloc") = false from rfl, beq_self_eq_true, Bool.false_eq_true, if_true,
    if_false] at h
  split at h <;> try contradiction
  split at h
  · split at h <;> try contradiction
    obtain ⟨_, _, _, _, rfl⟩ := Heap.free_iff.mp h; rfl
  · split at h <;> cases h; rfl
  · cases h

/-- `malloc` and `free` are the functions of CompCert. -/
theorem heap_calls [ExternalCalls] {X : Model} {calm : Calm} (hX : AgreesAs X calm) {name : String} {sg : Signature}
    {vs : List Val} {m m' : Mem} {v : Val} {Z : Log} (h : heap X name sg vs m = some (v, m', Z)) (ge : Senv.T)
    (t : Trace) (v₁ : Val) (m₁ : Mem) :
    external_call (extern name sg) ge vs m t v₁ m₁ ↔ t = events Z ∧ v₁ = v ∧ m₁ = m' := by
  by_cases h₁ : name = "malloc"
  · subst h₁
    obtain ⟨_, rfl, hs⟩ := heap_malloc h
    constructor
    · intro hs'
      have : t = E0 := by cases hs'; rfl
      subst this
      exact ⟨rfl, external_call_deterministic hs' (hs ge)⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact hs ge
  · by_cases h₂ : name = "free"
    · subst h₂
      obtain ⟨_, hs⟩ := heap_free h
      constructor
      · intro hs'
        have : t = E0 := by cases hs' <;> rfl
        subst this
        exact ⟨(heap_free_events h).symm, external_call_deterministic hs' (hs ge)⟩
      · rintro ⟨rfl, rfl, rfl⟩; rw [heap_free_events h]; exact hs ge
    · exact hX.calls ((heap_other h₁ h₂).symm.trans h) ge t v₁ m₁

/-- `X` with `malloc`. Blocks from it stay when the function returns that asked for them. -/
theorem AgreesAs.allocator [ExternalCalls] {X : Model} {calm : Calm} (hX : AgreesAs X calm) (hc : calm.same = true) :
    AgreesAs (allocator X) ⟨true, false⟩ :=
  ⟨allocator_natural hX.natural, allocator_local hX.local_ hc, fun h => heap_calls hX (allocator_heap h)⟩

/-- `X` with `malloc` and `free`. -/
theorem AgreesAs.heap [ExternalCalls] {X : Model} {calm : Calm} (hX : AgreesAs X calm) :
    AgreesAs (heap X) ⟨false, false⟩ :=
  ⟨heap_natural hX.natural, heap_local hX.local_, heap_calls hX⟩

theorem visible_inv {vs : Vars} {a b : Ident} (h : visible vs a = some b) :
    a = b ∧ a ∉ vs.map (·.2.1) := by
  unfold visible at h
  split at h
  · contradiction
  · cases h; exact ⟨rfl, by assumption⟩

theorem entry_refl {xs : Vars} {N : Names} : ListForall2 EntryRel
    (xs.map fun x => (x.1, N.size x.2.2, true)) (xs.map fun x => (x.1, N.size x.2.2, true)) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl, rfl, rfl⟩ ih

variable [ExternalCalls] {X : Model} {r : Int32 × Trace} {n : Nat} {w : World} {f : C.fundef} {f' : function}

/-- An activation whose calls have their typed results. -/
theorem activation {calm : Calm} (hX : AgreesAs X calm) (hP : Suits T X) (L : Linked T ge Λ' code') (hcalls : Calls ge r X T.names Λ' code' n)
    (hg : Global Λ' code' w Λ code) (hf : trFun T f = some f') {vs vs' : List Val}
    (hvs : ListRel w vs vs') {v : Val} {m₁ : Mem} {Z : Log}
    (hr : runFun T.names Λ (callWith X T.names Λ code n) n f vs w.left = some (v, m₁, Z)) {k : cont}
    {O : Trace} (hk : call_cont k = k)
    (next : ∀ (u : World) (v' : Val), w ≤ u → u.left = m₁ → u.rel v v' →
      Runs ge r (O ++ events Z) (.Returnstate v' k u.right)) :
    Runs ge r O (.Callstate (.Internal f') vs' k w.right) := by
  obtain ⟨hnest, xs, ys, hx, hy, hnames, hret, hbody, _, hps, hvars⟩ := trFun_inv hf
  have hframe : sizes T.names true (frame f) =
      some ((xs ++ ys).map fun x => (x.1, T.names.size x.2.2, true)) := by
    rw [frame, sizes_append, (vars_types hx.1).2, (vars_types hy).2]; simp
  -- the typed activation
  unfold runFun at hr
  obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨R, hR, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨ds, hds, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨is, his, hr⟩ := Option.bind_eq_some_iff.mp hr
  rw [hret] at hR; cases hR
  rw [hframe] at hds
  rw [hnest] at his
  obtain rfl : is = [] := by simpa [sizes] using his.symm
  have hpos := sizes_pos true hframe
  obtain ⟨u, hu, hl, hr', hE⟩ := allocate_sim hpos entry_refl w
  have hfresh := allocate_fresh ds w.right
  have hlen := allocate_fresh ds w.left
  cases hds
  obtain ⟨e, halloc, hout, hhold⟩ := alloc_vars (ge := ge) L.env (xs ++ ys) empty_env w.right hnames
  rw [List.append_nil] at hr
  revert hr
  generalize ha : allocate ((xs ++ ys).map fun x => (x.1, T.names.size x.2.2, true)) w.left = p at *
  generalize ha' : allocate ((xs ++ ys).map fun x => (x.1, T.names.size x.2.2, true)) w.right = p' at *
  rcases p with ⟨E, m⟩
  rcases p' with ⟨E', m'⟩
  dsimp only at hl hr' hE hfresh hlen halloc hhold
  subst hl hr'
  dsimp only
  intro hr
  obtain ⟨m₂, hb, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨m₂', hb', u₂, hu₂, rfl, rfl⟩ := bindParams_sim f.fd_params u hE (hvs.mono hu) _ hb
  obtain ⟨⟨o, m₃, V⟩, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨v₁, m₄, Y⟩, hx', hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨m₅, hfree, hr⟩ := Option.bind_eq_some_iff.mp hr
  cases hr
  simp only [events_settle, events_before, events_append, events_paramReads, List.nil_append] at next
  have hw₂ := w.le_trans hu hu₂
  have hE₂ := SlotsRel.mono hu₂ hE
  -- the parameters in Csem
  have hbind := bind_vars (e := e) L.env f.fd_params xs ys E' vs' u.right u₂.right (params_calm hx.1 hx.2) hhold hb'
  have hblocks := env_blocks L.env hhold hnames
    (fun a ha => (hout a ha).trans (PTree.gempty ..))
  have hblocks' : ((E'.map whole).map (·.1)).Nodup := by
    rw [List.map_map]; exact hfresh.2.1
  let A : Act := ⟨X, T.scope (xs ++ ys), Λ', code', n, ⟨T.names, Λ, callWith X T.names Λ code n, E⟩,
    ⟨T.names, Λ', callWith X T.names Λ' code' n, E'⟩, ge, e, f', f'.fn_return, r, u₂⟩
  have ok : A.Ok := by
    refine ⟨⟨rfl, L.env.symm, L.still, L.flat, hX.natural, hX.local_.weaken (by simp) (by simp),
      hX.sound (Genv.to_senv ge.genv_genv), ?_, ?_, hcalls, ?_, ?_⟩, ⟨⟨rfl, hg.layout.mono hw₂,
      (call_rel hX.natural L.flat hg n).mono hw₂, hE₂⟩, code, hg.mono hw₂, rfl⟩, rfl, L.atom, ?_⟩
    · intro id t a b ha hb
      simp only [A, Table.scope] at ha
      simp only [A, Ctx.find] at hb
      rcases Holds.lookup hhold id.stamp with ⟨h₁, h₂⟩ | ⟨a', t', b', n', h₁, h₂, h₃⟩
      · rw [h₁] at ha
        rw [h₂] at hb
        obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨rfl, hn⟩ := visible_inv ha
        exact .inr ⟨(hout _ hn).trans (PTree.gempty ..), L.symbol hc hb⟩
      · rw [h₁] at ha
        rw [h₂] at hb
        cases hb
        dsimp only at ha
        split at ha
        · rename_i ht; cases ha; exact .inl (ht ▸ h₃)
        · contradiction
    · intro c t a b ha hb
      obtain ⟨d, hd, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨rfl, hn⟩ := visible_inv ha
      exact .inr ⟨(hout _ hn).trans (PTree.gempty ..), L.literal hd hb⟩
    · intro id us a t ha
      simp only [A, Table.scope] at ha
      rcases Holds.lookup hhold id.stamp with ⟨h₁, h₂⟩ | ⟨a', t', b', n', h₁, h₂, h₃⟩
      · rw [h₁] at ha
        obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp ha
        cases ha
        obtain ⟨rfl, hn⟩ := visible_inv hc
        refine ⟨hP.plain hx, fun hb => ?_, fun b hb => ?_⟩
        · simp only [A, Ctx.find] at hb
          rwa [h₂] at hb
        · obtain ⟨name, t, ts, r, cc, cc', j, t', b', h₀, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := L.variant hx b hb
          exact ⟨name, t, ts, r, cc, cc', j, t', b', h₀, h₃, h₄, h₅, h₆, h₇, h₈,
            .inr ⟨(hout _ hn).trans (PTree.gempty ..), h₉⟩⟩
      · rw [h₁] at ha
        contradiction
    · intro g hg
      obtain ⟨id, ty, rfl, h₀, h₁, ht⟩ := Table.scope_absolute hg
      refine ⟨id, ty, rfl, ht, hX.absolute (Genv.to_senv ge.genv_genv), fun hb => ?_, L.absolute _ h₀⟩
      rcases Holds.lookup hhold id.stamp with ⟨_, h₂⟩ | ⟨a', t', b', n', h₂, _⟩
      · simp only [A, Ctx.find] at hb
        rwa [h₂] at hb
      · rw [h₁] at h₂; cases h₂
    · intro z hz
      obtain ⟨m, hm⟩ : ∃ m, Mem.free_list z.right (E'.map whole) = some m := by
        have hz' := SlotsRel.mono hz hE₂
        have free : ∀ (E' : List (Nat × Block × Int)) (m : Mem), (E'.map (·.2.1)).Nodup →
            (∀ s ∈ E', ∀ o, 0 ≤ o → o < s.2.2 → perm m s.2.1 o .Cur .Freeable) →
            ∃ m', Mem.free_list m (E'.map whole) = some m' := by
          intro E'
          induction E' with
          | nil => exact fun m _ _ => ⟨m, rfl⟩
          | cons s E' ih =>
            intro m hd hp
            simp only [List.map_cons, List.nodup_cons] at hd
            obtain ⟨m₂, hf⟩ := Mem.range_perm_free m s.2.1 0 s.2.2 fun o ho =>
              hp s (by simp) o ho.1 ho.2
            simp only [List.map_cons, whole, Mem.free_list, hf]
            refine ih m₂ hd.2 fun t ht o h₁ h₂ => Mem.perm_free_1 _ _ _ _ _ hf _ _ _ _
              (.inl fun he => hd.1 (List.mem_map.mpr ⟨t, ht, he⟩)) (hp t (by simp [ht]) o h₁ h₂)
        refine free E' z.right hfresh.2.1 fun s hs o h₁ h₂ => ?_
        obtain ⟨t, ht, hr⟩ := forall2_right hz' s hs
        exact hr.2.2.2.own o h₁ (by rw [hr.2.2.1]; exact h₂)
      exact ⟨m, free_perm hblocks hblocks' hm⟩
  -- the end
  have leaves : Leaves A k v₁ m₄ (O ++ events Y) := by
    intro z v' m' hz hl hv' hm'
    subst hl
    have hzw := w.le_trans hw₂ hz
    have hElen : E.length = ((xs ++ ys).map fun x => (x.1, T.names.size x.2.2, true)).length := hlen.2.2
    rw [← hElen] at hfree
    obtain ⟨y, hy, hmap, hyl, hfr⟩ := leave_function hzw (SlotsRel.mono hz hE₂) hfresh.2.1 hfresh.1
      E.length hfree
    have := free_perm hblocks hblocks' hfr
    change Mem.free_list z.right (blocks_of_env ge e) = _ at hm'
    rw [this] at hm'
    cases hm'
    rw [hk]
    exact next y v' hy hyl.symm (by change Val.inject y.map v₁ v'; rw [hmap]; exact hv')
  have hsound := sound ok f.fd_body f'.fn_body hbody
  have hrun := hsound.run n k u₂ o m₃ V O u₂.le_refl ho
    (finish_exits ok hsound.jumps rfl hk n o m₃ V Y O hx' leaves)
  -- entry
  have hl : f'.fn_params ++ f'.fn_vars = (xs ++ ys).map (·.2) := by rw [hps, hvars, List.map_append]
  refine Runs.unique_step (.inr (.step_internal_function f' _ k _ _ _ _ ?_
    (by rw [hl]; exact halloc) (by rw [hps]; exact hbind))) (by intro x hx; cases hx) ?_ hrun
  · have : var_names f'.fn_params ++ var_names f'.fn_vars = (xs ++ ys).map (·.2.1) := by
      rw [hps, hvars]; simp only [var_names, List.map_map, List.map_append]; rfl
    rw [this]
    exact Scalars.norepet hnames
  · intro t z hz
    rcases hz with hz | hz
    · cases hz
    cases hz with
    | step_internal_function _ _ _ _ _ _ _ _ ha hb =>
      rw [hl] at ha
      have heq := (Cexec.do_alloc_variables_complete ge ha).symm.trans
        (Cexec.do_alloc_variables_complete ge halloc)
      cases heq
      rw [hps] at hb
      cases Scalars.bind_unique hb hbind
      exact ⟨rfl, rfl⟩

/-- Calls of any depth have their typed results. -/
theorem Linked.calls {calm : Calm} (hX : AgreesAs X calm) (hP : Suits T X) (L : Linked T ge Λ' code') : ∀ n, Calls ge r X T.names Λ' code' n
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp only [callWith] at h; contradiction
  | n+1 => by
      intro w Λ code b b' t vs vs' v m₁ Z hg hb hvs h
      simp only [callWith] at h
      obtain ⟨c, hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d, hd, hf'⟩ := hg.code b c hf
      cases hb.symm.trans hd
      have hfd := L.code hf'
      cases hfd with
      | @defined f f' htr hfd =>
        obtain ⟨_, ht, h⟩ := Option.bind_eq_some_iff.mp h
        have ht : funType T.names f = some t := by simpa [guard] using ht
        refine ⟨.Internal f', ?_, Option.some.inj ((trFun_type htr).symm.trans ht), fun k O hk next =>
          activation hX hP L (L.calls hX hP n) hg htr hvs h hk next⟩
        simpa [Genv.find_funct] using hfd
      | external ht' hfd =>
        rename_i name u ts t' cc
        obtain ⟨_, ht, h⟩ := Option.bind_eq_some_iff.mp h
        have ht : T.names.type u = some t := by simpa [guard] using ht
        rw [ht'] at ht; cases ht
        dsimp only at h
        obtain ⟨⟨v', m', Z'⟩, h', y, hy, hl, hr, hZ, hv⟩ := hX.natural name _ w vs vs' hvs _ h
        dsimp only at hl hr hZ hv
        subst hl hr
        refine ⟨.External _ ts t' cc, by simpa [Genv.find_funct] using hfd, rfl, fun k O hk next => ?_⟩
        refine .next (by intro x hx; cases hx) ⟨_, _, .inr (.step_external_function _ _ _ _ _ _ _ _ _ _
          ((hX.calls h' _ _ _ _).mpr ⟨rfl, rfl, rfl⟩))⟩ ?_
        intro s z hz
        rcases hz with hz | hz
        · cases hz
        cases hz with
        | step_external_function _ _ _ _ _ _ _ _ _ _ hext =>
          obtain ⟨rfl, rfl, rfl⟩ := (hX.calls h' _ _ _ _).mp hext
          rw [hZ.events]
          exact next y _ hy rfl hv

end LCC.Cfrontend.C2CProof.Objects
