/-
  Running the functions of a unit. An activation is correct when the
  calls it makes are. Induction on the depth of the typed evaluation then
  gives every call its result, in every evaluation order and memory, also
  for functions that call each other.
-/
import LCC.Cfrontend.C2CScalarJump

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Csem Ctypes Csyntax Cop
open Cparser.CSemantics.Scalars hiding Args
open Cparser.CSemantics.Calls (functions)

variable [ExternalCalls] {A : Ctx} {s : C.stmt} {k : cont} {n : Nat} {o : Flow}

/-- The jumps of an activation. The typed evaluator follows them from the
    top of the body, and so does Csem from any place in it. -/
theorem finish_exits (hs : Jumps A s) (hbody : A.f.fn_body = trS A.F s) (hk : call_cont k = k)
    {v : Val} (next : ∀ m, Grows noCells A.m₀ m → Exits A.ge A.r (.Returnstate v k m)) :
    ∀ N o, finish (fun l σ => resume A.φ A.R n (.label l) σ s) N o = some v → After A k o := by
  intro N
  induction N with
  | zero =>
    intro o h
    cases o <;> simp only [finish] at h <;> try contradiction
    cases h
    intro m hg
    rw [hk]; exact next m hg
  | succ N ih =>
    intro o h
    cases o <;> simp only [finish] at h <;> try contradiction
    · cases h
      intro m hg
      rw [hk]; exact next m hg
    · rename_i l ρ
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨o', ho', h⟩ := h
      intro m k' hk' hr
      obtain ⟨u, k'', hf, _, go⟩ := hs.found l k (resume_holds ho')
      have hfind : find_label (A.F l) A.f.fn_body (call_cont k') = some (u, k'') := by
        rw [hbody, hk', hk]; exact hf
      exact Exits.of_statement (.step_goto _ _ _ _ _ _ _ hfind) (by only)
        (go n ρ o' m ho' hr (ih o' h))

/-- The functions in scope are installed, and calls have their results. -/
def Installs (F : Names) (Γ : Sigs) (φ : Oracle) (ge : genv)
    (Q : fundef → List Val → Val → Prop) : Prop :=
  ∀ id k ks, Γ.lookup id = some (k, ks) →
    ∃ b fd, Genv.find_symbol ge.genv_genv (F id.name) = some b ∧
      Genv.find_funct_ptr ge.genv_genv b = some fd ∧
      type_of_fundef fd = .Tfunction (ks.map kindType) (kindType k) cc_default ∧
      ∀ vs v, CSemantics.Scalars.Args vs ks → φ id.stamp vs = some v → Q fd vs v

omit [ExternalCalls] in
theorem fresh_names {Γ : Sigs} {f : C.fundef} (h : funOk Γ f) {ids : Vars}
    (hi : ids.map Prod.fst = (frame f).map Prod.fst) :
    (ids.map (·.1.name)).Nodup ∧ ∀ id t, Γ.lookup id = some t → ∀ p ∈ ids, p.1.name ≠ id.name := by
  simp only [funOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hfresh⟩, hn⟩, _⟩, _⟩ := h
  have he : ids.map (·.1.name) = (frame f).map (·.1.name) := by
    have := congrArg (List.map C.ident.name) hi
    simpa only [List.map_map, Function.comp_def] using this
  refine ⟨by rw [he]; exact hn, fun id t ht p hp hname => ?_⟩
  obtain ⟨q, hq, hpq⟩ := List.mem_map.mp (hi ▸ List.mem_map.mpr ⟨p, hp, rfl⟩ :
    p.1 ∈ (frame f).map Prod.fst)
  have h₁ := List.all_eq_true.mp hfresh q hq
  have h₂ := List.all_eq_true.mp h₁ _ (lookup_mem ht)
  simp only [Bool.and_eq_true, bne_iff_ne] at h₂
  exact h₂.1 (by rw [hpq]; exact hname.symm)

/-- One activation, given that its calls come back with the results of φ. -/
theorem activation {F : Names} {Γ : Sigs} {φ : Oracle} {ge : genv}
    {Q : fundef → List Val → Val → Prop} {f : C.fundef} (hF : Function.Injective F)
    (hΓ : Ordinary Γ) (hf : funOk Γ f) (hn : normal f.fd_body) (hφ : WellCalled Γ φ)
    (hQ : Installs F Γ φ ge Q) (hR : Returns ge Q) {R : C.ikind} {ks : List C.ikind}
    (hs : signature f = some (R, ks)) {vs : List Val} (ha : CSemantics.Scalars.Args vs ks) {v : Val}
    (hv : runFun φ n f vs = some v) (hk : call_cont k = k) {m : Mem} {r : Int32}
    (next : ∀ m', Grows noCells m m' → Exits ge r (.Returnstate v k m')) :
    Exits ge r (.Callstate (.Internal (trFun F f)) vs k m) := by
  obtain ⟨xs, ys, hx, hd, hstamps, hy, hbody⟩ := funOk_slots hf
  have hids : (xs ++ ys).map Prod.fst = (frame f).map Prod.fst := by
    rw [frame, List.map_append, List.map_append, slots_fst hx, slots_fst hy]
  obtain ⟨hnames, hfresh⟩ := fresh_names hf hids
  have hargs : CSemantics.Scalars.Args vs (xs.map Prod.snd) := by
    obtain ⟨k', _, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨ks', hks, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    rw [slots_snd hx] at hks
    cases hks
    exact ha
  simp only [runFun, bind, Option.bind_eq_some_iff] at hv
  obtain ⟨_, _, ρ, hρ, o, ho, hv⟩ := hv
  obtain ⟨ht, hz⟩ := bindParams_typed hx hargs
    (fun p hp q hq => hd p (by simp [hp]) q (by simp [hq])) hρ
  have ht : Typed (xs ++ ys) ρ := by
    intro p hp v hv
    rcases List.mem_append.mp hp with hp | hp
    · exact ht p hp v hv
    · rw [hz p.1.stamp] at hv
      · contradiction
      · intro q hq he
        rw [List.map_append, List.nodup_append] at hstamps
        exact hstamps.2.2 _ (List.mem_map.mpr ⟨q, hq, rfl⟩) _ (List.mem_map.mpr ⟨p, hp, rfl⟩) he
  refine enter hF hx hy hnames hstamps hargs hρ (Realizes.none (fun _ => none) m)
    fun loc e σ m' ent => ?_
  let A : Ctx := ⟨F, Γ, xs ++ ys, loc, φ, ge, e, Q, m, trFun F f, f.fd_ret, r⟩
  have ok : A.Ok := by
    refine ⟨⟨hΓ, ent.layout, hd, hφ, ?_⟩, hR, rfl, hF⟩
    intro id k ks hi
    exact ⟨ent.hidden id.name (hfresh id _ hi), hQ id k ks hi⟩
  have hsound := sound ok f.fd_body hbody hn
  exact hsound.run n ρ o k m' ho ⟨σ, ent.active, ent.holds, ht⟩
    (finish_exits hsound.jumps rfl hk next n o hv)

/-! ## All functions of the unit -/

/-- The unit is installed in the global environment under the names F. -/
structure Linkage (p : C.program) (Γ : Sigs) (F : Names) (ge : genv) : Prop where
  sigs : sigs p = some Γ
  stamps : (Γ.map (·.1.stamp)).Nodup
  good : ∀ g ∈ p, globalOk Γ g
  lowered : lowered p
  normal : ∀ f l, ⟨.Gfundef f, l⟩ ∈ p → normal f.fd_body
  ordinary : Ordinary Γ
  injective : Function.Injective F
  symbol : ∀ f l, ⟨.Gfundef f, l⟩ ∈ p → ∃ b, Genv.find_symbol ge.genv_genv (F f.fd_name.name) = some b ∧
    Genv.find_funct_ptr ge.genv_genv b = some (.Internal (trFun F f))

/-- The results of the typed calls with budget n, for converted functions. -/
def results (p : C.program) (F : Names) (n : Nat) : fundef → List Val → Val → Prop := fun fd vs v =>
  ∃ f l k ks, ⟨.Gfundef f, l⟩ ∈ p ∧ fd = .Internal (trFun F f) ∧ signature f = some (k, ks) ∧
    CSemantics.Scalars.Args vs ks ∧ call (functions p) n f.fd_name.stamp vs = some v

omit [ExternalCalls] in
/-- Every signature belongs to a function. -/
theorem sigs_mem {p : C.program} {Γ : Sigs} (h : sigs p = some Γ) {id : C.ident}
    {t : C.ikind × List C.ikind} (hm : (id, t) ∈ Γ) :
    ∃ f l, ⟨.Gfundef f, l⟩ ∈ p ∧ f.fd_name = id ∧ signature f = some t := by
  induction p generalizing Γ with
  | nil => cases h; contradiction
  | cons g gs ih =>
    rcases g with ⟨d, l⟩
    cases d with
    | Gfundef f =>
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨Γ', hg, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact ⟨f, l, .head _, rfl, hs⟩
      · obtain ⟨f', l', h₁, h₂⟩ := ih hg hm
        exact ⟨f', l', .tail _ h₁, h₂⟩
    | _ =>
      obtain ⟨f', l', h₁, h₂⟩ := ih h hm
      exact ⟨f', l', .tail _ h₁, h₂⟩

omit [ExternalCalls] in
theorem mem_sigs {p : C.program} {Γ : Sigs} (h : sigs p = some Γ) {f : C.fundef} {l : C.location}
    (hf : ⟨.Gfundef f, l⟩ ∈ p) : ∃ t, (f.fd_name, t) ∈ Γ := by
  induction p generalizing Γ with
  | nil => contradiction
  | cons g gs ih =>
    rcases g with ⟨d, l'⟩
    cases d with
    | Gfundef g =>
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨Γ', hg, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rcases List.mem_cons.mp hf with hf | hf
      · cases hf; exact ⟨_, .head _⟩
      · obtain ⟨t, ht⟩ := ih hg hf
        exact ⟨t, .tail _ ht⟩
    | _ =>
      rcases List.mem_cons.mp hf with hf | hf
      · cases hf
      · exact ih h hf

omit [ExternalCalls] in
/-- A function is found under its stamp. -/
theorem functions_lookup {p : C.program} {Γ : Sigs} (h : sigs p = some Γ)
    (hn : (Γ.map (·.1.stamp)).Nodup) {f : C.fundef} {l : C.location} (hf : ⟨.Gfundef f, l⟩ ∈ p) :
    (functions p).lookup f.fd_name.stamp = some f := by
  induction p generalizing Γ with
  | nil => contradiction
  | cons g gs ih =>
    rcases g with ⟨d, l'⟩
    cases d with
    | Gfundef g =>
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨Γ', hg, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      simp only [functions, List.lookup_cons]
      rcases List.mem_cons.mp hf with hf | hf
      · cases hf; simp
      · have ho : f.fd_name.stamp ≠ g.fd_name.stamp := by
          obtain ⟨t, ht⟩ : ∃ t, (f.fd_name, t) ∈ Γ' := mem_sigs hg hf
          exact fun he => hn.1 _ ht he
        rw [beq_eq_false_iff_ne.mpr ho]
        exact ih hg hn.2 hf
    | _ =>
      rcases List.mem_cons.mp hf with hf | hf
      · cases hf
      · exact ih h hn hf

omit [ExternalCalls] in
theorem trFun_type {f : C.fundef} {F : Names} {k : C.ikind} {ks : List C.ikind}
    (h : signature f = some (k, ks)) :
    type_of_fundef (.Internal (trFun F f)) = .Tfunction (ks.map kindType) (kindType k) cc_default := by
  obtain ⟨k', hk, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ks', hks, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hp : ∀ ps : List (C.ident × C.typ), ∀ ks, ps.mapM (fun p => kind p.2) = some ks →
      ps.map (fun p => cty p.2) = ks.map kindType := by
    intro ps
    induction ps with
    | nil => intro ks h; cases h; rfl
    | cons p ps ih =>
      intro ks h
      rw [List.mapM_cons] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs, hxs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rw [List.map_cons, List.map_cons, ih xs hxs, kind_inv hx, cty_int]
  have hr : cty f.fd_ret = kindType k := by rw [kind_inv hk, cty_int]
  have hvars : (trFun F f).fn_params.map Prod.snd = ks.map kindType := by
    rw [← hp _ _ hks]; simp [trFun]
  show Ctypes.type.Tfunction _ (cty f.fd_ret) cc_default = _
  rw [hr]
  congr 1

variable {p : C.program} {Γ : Sigs} {F : Names} {ge : genv}

omit [ExternalCalls] in
theorem Linkage.installs (h : Linkage p Γ F ge) (N : Nat) :
    Installs F Γ (call (functions p) N) ge (results p F N) := by
  intro id k ks hi
  obtain ⟨f, l, hf, rfl, hs⟩ := sigs_mem h.sigs (lookup_mem hi)
  obtain ⟨b, hb, hp⟩ := h.symbol f l hf
  exact ⟨b, _, hb, hp, trFun_type hs, fun vs v ha hv => ⟨f, l, k, ks, hf, rfl, hs, ha, hv⟩⟩

theorem Linkage.activation (h : Linkage p Γ F ge) {N : Nat} (hR : Returns ge (results p F N))
    {f : C.fundef} {l : C.location} (hf : ⟨.Gfundef f, l⟩ ∈ p) {R : C.ikind} {ks : List C.ikind}
    (hs : signature f = some (R, ks)) {vs : List Val} (ha : CSemantics.Scalars.Args vs ks) {v : Val}
    (hv : runFun (call (functions p) N) n f vs = some v) (hk : call_cont k = k) {m : Mem} {r : Int32}
    (next : ∀ m', Grows noCells m m' → Exits ge r (.Returnstate v k m')) :
    Exits ge r (.Callstate (.Internal (trFun F f)) vs k m) :=
  Scalars.activation h.injective h.ordinary (h.good _ hf) (h.normal f l hf)
    (call_typed h.sigs h.stamps h.good h.lowered N) (h.installs N) hR hs ha hv hk next

/-- Calls of any depth come back with the typed result. -/
theorem Linkage.returns (h : Linkage p Γ F ge) : ∀ N, Returns ge (results p F N) := by
  intro N
  induction N with
  | zero =>
    rintro fd vs v ⟨_, _, _, _, _, _, _, _, hv⟩
    rw [call] at hv
    contradiction
  | succ N ih =>
    rintro fd vs v ⟨f, l, k, ks, hf, rfl, hs, ha, hv⟩ r K m hk next
    rw [call] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨g, hg, hv⟩ := hv
    cases (functions_lookup h.sigs h.stamps hf).symm.trans hg
    exact h.activation ih hf hs ha hv hk next

/-- Running the typed function fixes every Csem execution from the entry
    of the converted one, wherever it is called from. -/
theorem Linkage.exits (h : Linkage p Γ F ge) {N : Nat} {f : C.fundef} {l : C.location}
    (hf : ⟨.Gfundef f, l⟩ ∈ p) {R : C.ikind} {ks : List C.ikind}
    (hs : signature f = some (R, ks)) {vs : List Val} (ha : CSemantics.Scalars.Args vs ks) {v : Val}
    (hv : runFun (call (functions p) N) n f vs = some v) (hk : call_cont k = k) {m : Mem} {r : Int32}
    (next : ∀ m', Grows noCells m m' → Exits ge r (.Returnstate v k m')) :
    Exits ge r (.Callstate (.Internal (trFun F f)) vs k m) :=
  h.activation (h.returns N) hf hs ha hv hk next

end LCC.Cfrontend.C2CProof.Scalars
