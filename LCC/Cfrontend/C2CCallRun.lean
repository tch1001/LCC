/-
  Running the functions of a unit. An activation is correct when the
  calls it makes are. Induction on the depth of the typed evaluation then
  gives every call its result, in every evaluation order and memory.
-/
import LCC.Cfrontend.C2CCallFunction

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct
open Cparser.CSemantics.Calls hiding intTy

theorem params_length {fd : C.fundef} {Γp : Scope}
    (h : fd.fd_params.map Prod.fst = Γp.map Prod.fst) : fd.fd_params.length = Γp.length := by
  simpa using congrArg List.length h

theorem Converted.type {S : Sigs} {Φ : Scope} {f : C.fundef} {g : function}
    (h : Converted S Φ f g) : type_of_fundef (.Internal g) = funType f.fd_params.length := by
  obtain ⟨Γp, Γl, u, rfl, hp, _⟩ := h
  rw [params_length hp]
  have : ∀ Γ : Scope, (variables Γ).map Prod.snd = List.replicate Γ.length type_int32s := by
    intro Γ
    induction Γ with
    | nil => rfl
    | cons p Γ ih =>
      rw [List.length_cons, List.replicate_succ, ← ih]
      rfl
  unfold funType
  rw [← this Γp]
  rfl

/-- One activation, given that its calls come back with the results of φ. -/
theorem Converted.exits [ExternalCalls] {S : Sigs} {Φ : Scope} {fd : C.fundef} {g : function}
    (h : Converted S Φ fd g) {ge : genv} {R : Results} {φ : Oracle} (hR : Returns ge R)
    (link : ∀ id n i, (id, n) ∈ S → (id, i) ∈ Φ →
      ∃ b fd, Genv.find_symbol ge.genv_genv i = some b ∧
        Genv.find_funct_ptr ge.genv_genv b = some fd ∧ type_of_fundef fd = funType n ∧
        ∀ vs v, φ id.stamp vs = some v → R fd (vs.map .Vint) (.Vint v))
    {n : Nat} {vs : List Int32} {v r : Int32} (hv : runFun φ n fd vs = some v) {k : cont}
    (hk : call_cont k = k) {m : Mem}
    (next : ∀ m', Grows m m' → Exits ge r (.Returnstate (.Vint v) k m')) :
    Exits ge r (.Callstate (.Internal g) (vs.map .Vint) k m) := by
  obtain ⟨Γp, Γl, u, rfl, hp, hl, hd, hn, hu, hfree⟩ := h
  unfold runFun at hv
  simp only [bind, Option.bind_eq_some_iff] at hv
  obtain ⟨ρ, he, o, ho, hv⟩ := hv
  cases o <;> try contradiction
  cases hv
  refine Exits.enter he hp hl hd hn fun e m' ha => ?_
  refine hu.exits (R := R) ⟨hR, ?_⟩ ha ho _ rfl k r ?_
  · intro id n i hm hi
    obtain ⟨b, fd, hb, hf, ht, hr⟩ := link id n i (List.mem_filter.mp hm).1 hi
    exact ⟨ha.only i (hfree id n i hm hi), b, fd, hb, hf, ht, fun vs v _ => hr vs v⟩
  · intro m'' hg
    rw [hk]
    exact next m'' hg

/-! ## All functions of the unit -/

/-- A function of the unit with its conversion. `sigs` and `atoms` are the
    functions which were in scope. -/
structure Entry where
  source : C.fundef
  atom : Ident
  target : function
  sigs : Sigs
  atoms : Scope

/-- The table T describes the global environment. Every function in scope
    of another one is in the table under the atom used by the calls. -/
structure Linkage (ge : genv) (E : Funs) (T : List Entry) : Prop where
  code : ∀ x ∈ T, Converted x.sigs x.atoms x.source x.target
  symbol : ∀ x ∈ T, ∃ b, Genv.find_symbol ge.genv_genv x.atom = some b ∧
    Genv.find_funct_ptr ge.genv_genv b = some (.Internal x.target)
  source : ∀ x ∈ T, E.lookup x.source.fd_name.stamp = some x.source
  scope : ∀ x ∈ T, ∀ id n i, (id, n) ∈ x.sigs → (id, i) ∈ x.atoms →
    ∃ y ∈ T, y.source.fd_name = id ∧ y.atom = i ∧ y.source.fd_params.length = n

/-- The results of the typed calls with budget n, for converted functions. -/
def results (E : Funs) (T : List Entry) (n : Nat) : Results := fun fd vs v =>
  ∃ x ∈ T, ∃ ws w, fd = .Internal x.target ∧ vs = ws.map .Vint ∧ v = .Vint w ∧
    call E n x.source.fd_name.stamp ws = some w

variable {ge : genv} {E : Funs} {T : List Entry}

theorem Linkage.link (h : Linkage ge E T) (N : Nat) {x : Entry} (hx : x ∈ T) (id : C.ident)
    (n : Nat) (i : Ident) (hs : (id, n) ∈ x.sigs) (hi : (id, i) ∈ x.atoms) :
    ∃ b fd, Genv.find_symbol ge.genv_genv i = some b ∧
      Genv.find_funct_ptr ge.genv_genv b = some fd ∧ type_of_fundef fd = funType n ∧
      ∀ vs v, call E N id.stamp vs = some v → results E T N fd (vs.map .Vint) (.Vint v) := by
  obtain ⟨y, hy, rfl, rfl, rfl⟩ := h.scope x hx id n i hs hi
  obtain ⟨b, hb, hf⟩ := h.symbol y hy
  exact ⟨b, _, hb, hf, (h.code y hy).type, fun vs v hv => ⟨y, hy, vs, v, rfl, rfl, rfl, hv⟩⟩

theorem Linkage.returns [ExternalCalls] (h : Linkage ge E T) :
    ∀ N, Returns ge (results E T N) := by
  intro N
  induction N with
  | zero =>
    rintro fd vs v ⟨x, _, ws, w, _, _, _, hv⟩
    rw [call] at hv
    contradiction
  | succ N ih =>
    rintro fd vs v ⟨x, hx, ws, w, rfl, rfl, rfl, hv⟩ r k m hk next
    rw [call] at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨f, hf, hv⟩ := hv
    cases (h.source x hx).symm.trans hf
    exact (h.code x hx).exits ih (fun id n i hs hi => h.link N hx id n i hs hi) hv hk next

/-- Running the typed function fixes every Csem execution from the entry
    of the converted one, wherever it is called from. -/
theorem Linkage.exits [ExternalCalls] (h : Linkage ge E T) {x : Entry} (hx : x ∈ T)
    {N n : Nat} {vs : List Int32} {v r : Int32}
    (hv : runFun (call E N) n x.source vs = some v) {k : cont} (hk : call_cont k = k) {m : Mem}
    (next : ∀ m', Grows m m' → Exits ge r (.Returnstate (.Vint v) k m')) :
    Exits ge r (.Callstate (.Internal x.target) (vs.map .Vint) k m) :=
  (h.code x hx).exits (h.returns N) (fun id n i hs hi => h.link N hx id n i hs hi) hv hk next

end LCC.Cfrontend.C2CProof.Calls
