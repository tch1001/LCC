/-
  The driver's conversion of a whole unit of the scalar fragment. All
  functions are installed under the atoms of their names, and every Csem
  behaviour of the result is termination with the typed value. Both follow
  from the syntactic check of the unit and the typed evaluation alone.
-/
import LCC.Cfrontend.C2CScalarUnit
import LCC.Cfrontend.C2CCallProgram

namespace LCC.Cfrontend.C2CProof.Scalars
open Cparser Ctypes Csyntax Cop Csem Direct Driver.FrontendHook C2C.Proof
open Cparser.CSemantics.Scalars hiding Args prototype
open Cparser.CSemantics.Calls (functions)
open Calls (special)

/-! ## The declaration list -/

/-- The image of a declaration. The external function for a prototype does
    not depend on the names. -/
def trG (ext : C.decl → fundef) (F : Names) : C.globdecl → Option (Ident × C2C.globdef)
  | ⟨.Gfundef f, _⟩ => some (F f.fd_name.name, .Gfun (.Internal (trFun F f)))
  | ⟨.Gdecl d, _⟩ => some (F d.id.name, .Gfun (ext d))
  | _ => none

def declared : C.globdecl → Option String
  | ⟨.Gfundef f, _⟩ => some f.fd_name.name
  | ⟨.Gdecl d, _⟩ => some d.id.name
  | _ => none

variable {ext : C.decl → fundef} {F : Names} {p q : C.program}

theorem trG_fun (f : C.fundef) (l : C.location) (q : C.program) :
    (⟨.Gfundef f, l⟩ :: q).filterMap (trG ext F) =
      (F f.fd_name.name, .Gfun (.Internal (trFun F f))) :: q.filterMap (trG ext F) := rfl

theorem trG_decl (d : C.decl) (l : C.location) (q : C.program) :
    (⟨.Gdecl d, l⟩ :: q).filterMap (trG ext F) =
      (F d.id.name, .Gfun (ext d)) :: q.filterMap (trG ext F) := rfl

theorem trG_type (id : C.ident) (t : C.typ) (l : C.location) (q : C.program) :
    (⟨.Gtypedef id t, l⟩ :: q).filterMap (trG ext F) = q.filterMap (trG ext F) := rfl

theorem trG_names (q : C.program) :
    (q.filterMap (trG ext F)).map Prod.fst = (q.filterMap declared).map F := by
  induction q with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨g, l⟩ := g
    cases g <;> first | exact ih | exact congrArg (F _ :: ·) ih

theorem external_conv (env : Env.t) : ∃ ext : C.decl → fundef, ∀ d l, item ⟨.Gdecl d, l⟩ →
    Conv (C2C.convertFundecl env d) fun F => (F d.id.name, .Gfun (ext d)) := by
  have h : ∀ d, ∃ fd : fundef, ∀ l, item ⟨.Gdecl d, l⟩ →
      Conv (C2C.convertFundecl env d) fun F => (F d.id.name, .Gfun fd) := by
    intro d
    by_cases hd : ∃ l, item ⟨.Gdecl d, l⟩
    · obtain ⟨l, hd⟩ := hd
      rcases item_cases hd with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ |
        ⟨sto, id, ret, args, va, attr, _, h, _, hr, ha⟩ <;> cases h
      obtain ⟨x, xs, cc, hx⟩ := simple_function env ret args va attr hr ha
      unfold C2C.convertFundecl
      dsimp only [C.decl.ty, C.decl.id]
      rw [hx]
      exact ⟨_, fun _ _ => (Conv.intern id.name).map fun i => (i, (Globdef.Gfun _ : C2C.globdef))⟩
    · exact ⟨.External .EF_malloc [] .Tvoid cc_default, fun l hl => absurd ⟨l, hl⟩ hd⟩
  choose ext h using h
  exact ⟨ext, h⟩

/-- The list converts element by element. -/
theorem convert_globdecls {env : Env.t} (hook : C2C.PragmaHook) (hi : ∀ x ∈ q, item x)
    (hext : ∀ d l, item ⟨.Gdecl d, l⟩ →
      Conv (C2C.convertFundecl env d) fun F => (F d.id.name, .Gfun (ext d)))
    (hf : ∀ f l, ⟨.Gfundef f, l⟩ ∈ q → ∀ loc, Conv (C2C.convertFundef loc env f) fun F =>
      (F f.fd_name.name, .Gfun (.Internal (trFun F f)))) (acc : List (Ident × C2C.globdef)) :
    Conv (C2C.convertGlobdecls hook env acc q) fun F =>
      acc.reverse ++ q.filterMap (trG ext F) := by
  induction q generalizing acc with
  | nil =>
    rw [C2C.convertGlobdecls]
    simp only [List.filterMap_nil, List.append_nil]
    exact .pure _
  | cons g gs ih =>
    have ih := ih (fun x hx => hi x (.tail _ hx)) (fun f l h => hf f l (.tail _ h))
    rcases item_cases (hi g (.head _)) with ⟨f, loc, rfl⟩ | ⟨_, _, loc, rfl⟩ |
      ⟨sto, id, ret, args, va, attr, loc, rfl, _⟩
    · refine .stmt loc (c := C2C.convertFundef loc env f >>= fun g =>
        C2C.convertGlobdecls hook env (g :: acc) gs) (fun st d => rfl) ?_
      refine cast (congrArg _ ?_) ((hf f loc (.head _) loc).bind
        (h := fun g F => (g :: acc).reverse ++ gs.filterMap (trG ext F)) fun G => ih _)
      funext F
      simp [trG_fun]
    · refine .stmt loc (c := C2C.convertGlobdecls hook env acc gs) (fun st d => rfl) ?_
      refine cast (congrArg _ ?_) (ih acc)
      funext F
      simp [trG_type]
    · refine .stmt loc (c := C2C.convertFundecl env (.mk sto id (.TFun ret (some args) va attr) none)
        >>= fun g => C2C.convertGlobdecls hook env (g :: acc) gs) (fun st d => rfl) ?_
      refine cast (congrArg _ ?_) ((hext _ loc (hi _ (.head _))).bind
        (h := fun g F => (g :: acc).reverse ++ gs.filterMap (trG ext F)) fun G => ih _)
      funext F
      simp [trG_decl]

/-- A name that decides the result was interned. Else it could still get
    different atoms later. -/
theorem interned {α : Type} {c : C2C.C2CM α} {g : Names → α} {st st' : C2C.State}
    {d : Diagnostics.DiagState}
    (h : ∀ F, Extends F st'.atoms → c st d = .ok ((g F, st'), d)) {s : String}
    (hg : ∀ F F', g F = g F' → F s = F' s) : ∃ i, Atoms.lookup st'.atoms s = some i := by
  cases hl : Atoms.lookup st'.atoms s with
  | some i => exact ⟨i, rfl⟩
  | none =>
    exfalso
    obtain ⟨F, hF⟩ := Extends.exists st'.atoms
    obtain ⟨j, hj⟩ : ∃ j : Ident, F s ≠ j := by
      cases hs : F s with
      | xH => exact ⟨.xO .xH, nofun⟩
      | _ => exact ⟨.xH, nofun⟩
    have hF' : Extends (Function.update F s j) st'.atoms := by
      intro n i hi
      have : n ≠ s := by rintro rfl; rw [hl] at hi; contradiction
      rw [Function.update_of_ne this]
      exact hF n i hi
    have := (h F hF).symm.trans (h _ hF')
    injection this with this
    have := hg _ _ (congrArg (fun x => x.1.1) this)
    rw [Function.update_self] at this
    exact hj this

/-! ## The static check -/

/-- Bodies are in the normal form of SwitchNorm, and no function has a
    name that C2C treats specially. -/
def normalDef : C.globdecl → Bool
  | ⟨.Gfundef f, _⟩ => normal f.fd_body && !special f.fd_name.name
  | _ => true

/-- The syntactic check of a unit after the source passes. -/
def scalarProgram (p : C.program) : Bool :=
  shape p && lowered p && p.all item && p.all normalDef

/-- What the conversion of a unit establishes about its output. -/
structure Installed (p : C.program) (tp : Csyntax.program) (Γ : Sigs) (F : Names) : Prop where
  linkage : Linkage p Γ F (globalenv tp)
  main : F "main" = tp.prog_main
  memory : ∃ m, Genv.init_mem (program_of_program tp) = some m

theorem mem_mains {fs : List C.fundef} (h : mains p = some fs) (f : C.fundef) :
    f ∈ fs ↔ (∃ l, ⟨.Gfundef f, l⟩ ∈ p) ∧ f.fd_name.name = "main" := by
  induction p generalizing fs with
  | nil => cases h; simp
  | cons g gs ih =>
    obtain ⟨g, l⟩ := g
    cases g with
    | Gfundef g =>
      obtain ⟨fs', hfs, h⟩ := Option.bind_eq_some_iff.mp h
      have ih := ih hfs
      cases h
      split
      · rename_i hn
        rw [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨⟨l', h⟩, hm⟩)
          · exact ⟨⟨l, .head _⟩, eq_of_beq hn⟩
          · exact ⟨⟨l', .tail _ h⟩, hm⟩
        · rintro ⟨⟨l', h⟩, hm⟩
          rcases List.mem_cons.mp h with h | h
          · cases h; exact .inl rfl
          · exact .inr ⟨⟨l', h⟩, hm⟩
      · rename_i hn
        rw [ih]
        constructor
        · rintro ⟨⟨l', h⟩, hm⟩; exact ⟨⟨l', .tail _ h⟩, hm⟩
        · rintro ⟨⟨l', h⟩, hm⟩
          rcases List.mem_cons.mp h with h | h
          · cases h; exact absurd (beq_iff_eq.mpr hm) hn
          · exact ⟨⟨l', h⟩, hm⟩
    | Gdecl g =>
      obtain ⟨sto, id, ty, _ | i⟩ := g
      · unfold mains at h
        split at h
        · rw [ih h]
          simp
        · contradiction
      · contradiction
    | _ => contradiction

/-- Every Csem behaviour of an installed unit is silent termination with
    the typed result, in all evaluation orders. -/
theorem Installed.behaviors [ExternalCalls] {tp : Csyntax.program} {Γ : Sigs}
    (h : Installed p tp Γ F) (hmain : ∃ i, i.name = "main" ∧ (i, (.IInt, [])) ∈ Γ)
    {r : Int32} (hv : CSemantics.Scalars.Returns p r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨n, hv⟩ := hv
  unfold runProgram at hv
  simp only [bind, Option.bind_eq_some_iff] at hv
  obtain ⟨fs, hfs, hv⟩ := hv
  split at hv <;> try contradiction
  rename_i f
  obtain ⟨⟨l, hf⟩, hname⟩ := (mem_mains hfs f).mp (.head _)
  obtain ⟨i, hi, him⟩ := hmain
  obtain ⟨g, l', hg, hgi, hs⟩ := sigs_mem h.linkage.sigs him
  obtain rfl : g = f := by
    have := (mem_mains hfs g).mpr ⟨⟨l', hg⟩, by rw [hgi]; exact hi⟩
    simpa using this
  simp only [Option.bind_eq_some_iff] at hv
  obtain ⟨v, hv, hr⟩ := hv
  split at hr <;> try contradiction
  cases hr
  obtain ⟨m, hm⟩ := h.memory
  obtain ⟨b, hb, hp⟩ := h.linkage.symbol _ l hf
  have start : initial_state tp (.Callstate (.Internal (trFun F g)) [] .Kstop m) := by
    refine .initial_state_intro b _ m hm (by rw [← h.main, ← hname]; exact hb) hp ?_
    rw [trFun_type hs]
    rfl
  exact Exits.program start (h.linkage.exits hf hs (vs := []) (by simp only [CSemantics.Scalars.Args]) hv rfl fun m' _ => .done m')

/-! ## The complete converter -/

/-- No declaration that follows a function has its name. -/
theorem kept_names {Γ : Sigs} {S : C.ident → Prop} (hs : sigs p = some Γ)
    (hn : (Γ.map (·.1.name)).Nodup) (hg : ∀ g ∈ p, globalOk Γ g)
    (hS : ∀ id, Defined p id → S id) (hk : Kept S p q) {a b : C.program} {f : C.fundef}
    {l : C.location} (hq : q = a ++ ⟨.Gfundef f, l⟩ :: b) :
    f.fd_name.name ∉ b.filterMap declared := by
  have hnames : names q = Γ.map (·.1.name) := by rw [hk.names, sigs_names hs]
  have hnodup := hnames ▸ hn
  rw [hq, names_append] at hnodup
  have hnodup := (List.nodup_append.mp hnodup).2.1
  simp only [names, List.nodup_cons] at hnodup
  intro hm
  obtain ⟨x, hx, hd⟩ := List.mem_filterMap.mp hm
  have hxq : x ∈ q := by rw [hq]; exact List.mem_append_right _ (.tail _ hx)
  obtain ⟨hxp, hkept⟩ := hk.mem x hxq
  obtain ⟨x, lx⟩ := x
  cases x with
  | Gfundef g =>
    simp only [declared, Option.some.injEq] at hd
    exact hnodup.1 (by rw [← hd]; exact mem_names hx)
  | Gdecl d =>
    simp only [declared, Option.some.injEq] at hd
    have hok := hg _ hxp
    obtain ⟨sto, id, ty, _ | i⟩ := d
    · simp only [globalOk, Bool.and_eq_true] at hok
      have hok := hok.2
      have hfree : ¬ S id := hkept _ _ rfl
      unfold CSemantics.Scalars.prototype at hok
      split at hok <;> try contradiction
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
      rcases hok with ⟨hok, _⟩ | hok
      · have hm : f.fd_name.name ∈ Γ.map (·.1.name) := by
          rw [← hnames, hq]; exact mem_names (List.mem_append_right _ (.head _))
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        have := List.all_eq_true.mp hok p hp
        simp only [Bool.and_eq_true, bne_iff_ne] at this
        exact this.1 (he.trans hd.symm)
      · split at hok <;> try contradiction
        simp only [Bool.and_eq_true] at hok
        obtain ⟨g, l', hg', hid, _⟩ := sigs_mem hs (lookup_mem (eq_of_beq hok.2))
        exact hfree (hS _ ⟨g, l', hg', hid⟩)
    · contradiction
  | _ => cases hd

/-- The passes after clean-up. -/
theorem afterCleanup_unit {x y : C.program} {S : C.ident → Prop} (hp : scalarProgram p)
    (hi : ∀ g ∈ x, item g) (hx : names x = []) (hS : ∀ id, Defined p id → S id)
    (hk : Kept S p y) (st : C2C.State) (hr : Direct.Ready st) (ha : Regular st.atoms)
    (d : Diagnostics.DiagState) (hd : d.num_errors = 0) :
    ∃ tp st' Γ F, Direct.afterCleanup C2C.process_pragma (x ++ y) st d = .ok ((tp, st'), d) ∧
      Installed p tp Γ F ∧ ∃ i, i.name = "main" ∧ (i, (.IInt, [])) ∈ Γ := by
  simp only [scalarProgram, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨hshape, hlow⟩, hitem⟩, hnorm⟩ := hp
  obtain ⟨Γ, hs, hnames, hstamps, hmain, hgood⟩ := shape_sigs hshape
  have hbody : ∀ f l, ⟨.Gfundef f, l⟩ ∈ p → normal f.fd_body = true ∧
      special f.fd_name.name = false := fun f l h => by
    simpa [normalDef] using hnorm _ h
  have hΓ : Ordinary Γ := by
    rintro ⟨id, t⟩ hm
    obtain ⟨f, l, hf, rfl, _⟩ := sigs_mem hs hm
    exact (hbody f l hf).2
  have hitems : ∀ g ∈ x ++ y, item g := fun g hg => by
    rcases List.mem_append.mp hg with hg | hg
    · exact hi g hg
    · exact hitem g (hk.mem g hg).1
  have hfuns : ∀ f l, ⟨.Gfundef f, l⟩ ∈ x ++ y → ⟨.Gfundef f, l⟩ ∈ p := fun f l hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact absurd (mem_names hf) (by rw [hx]; nofun)
    · exact (hk.mem _ hf).1
  let env := C2C.translEnv Env.empty (x ++ y)
  obtain ⟨l, hc⟩ := composite_unit env hitems st d
  let st₀ := { st with currentLocation := l, comp_env := PTree.empty composite }
  obtain ⟨ext, hext⟩ := external_conv env
  have conv := convert_globdecls (ext := ext) C2C.process_pragma hitems hext (fun f l hf loc =>
    convert_fundef hΓ (hgood _ (hfuns f l hf)) (hbody f l (hfuns f l hf)).1 loc env) []
  obtain ⟨st₁, hreg, hstep, hg⟩ := conv st₀ d ha
  obtain ⟨F, hF, hinj⟩ := Extends.injective hreg
  let gl := (x ++ y).filterMap (trG ext F)
  have hgl : C2C.convertGlobdecls C2C.process_pragma env [] (x ++ y) st₀ d = .ok ((gl, st₁), d) :=
    hg F hF
  obtain ⟨m, hm, him⟩ := hmain
  obtain ⟨f, lf, hf, hfm, _⟩ := sigs_mem hs him
  obtain ⟨i, hlook⟩ : ∃ i, Atoms.lookup st₁.atoms "main" = some i := by
    refine interned hg fun F F' he => ?_
    simp only [List.reverse_nil, List.nil_append] at he
    have he := congrArg (List.map Prod.fst) he
    rw [trG_names, trG_names] at he
    refine List.map_inj_left.mp he "main" (List.mem_filterMap.mpr ⟨_,
      List.mem_append_right _ (hk.function hf), ?_⟩)
    simp [declared, hfm, hm]
  have hmainF : F "main" = i := hF _ _ hlook
  have hfun : FunctionsOnly gl := by
    intro id v hv
    obtain ⟨g, _, hv⟩ := List.mem_filterMap.mp hv
    obtain ⟨g, l⟩ := g
    cases g <;> simp [trG] at hv
  obtain ⟨defs, tp, st', hfin, hall, hdefs, hpm⟩ := Calls.finish_unit gl hfun i st₁ d hd
    hlook (by rw [hstep.flags]; exact hr.name) (hstep.strings.trans hr.strings)
    (hstep.wstrings.trans hr.wstrings)
  refine ⟨tp, st', Γ, F, ?_, ⟨⟨hs, hstamps, hgood, hlow, fun f l h => (hbody f l h).1, hΓ, hinj, ?_⟩,
    hmainF.trans hpm.symm, Calls.memory_unit hall⟩, m, hm, him⟩
  · unfold Direct.afterCleanup
    erw [bind_ok hc]
    change (C2C.convertGlobdecls C2C.process_pragma env [] (x ++ y) >>= finish) st₀ d = _
    rw [bind_ok hgl]
    exact hfin
  · intro f l hf
    obtain ⟨a, b, hy⟩ := List.append_of_mem (hk.function hf)
    have hfree := kept_names hs hnames hgood hS hk hy
    have hmap : PTree.get (F f.fd_name.name) (prog_defmap (program_of_program tp)) =
        some (.Gfun (.Internal (trFun F f))) := by
      unfold prog_defmap
      change PTree.get _ (PTree.of_list tp.prog_defs) = _
      have he : tp.prog_defs = (defs ++ (x ++ a).filterMap (trG ext F)) ++
          (F f.fd_name.name, .Gfun (.Internal (trFun F f))) :: b.filterMap (trG ext F) := by
        rw [hdefs]
        simp only [gl, hy, List.filterMap_append, trG_fun, List.append_assoc]
      rw [he]
      refine PTree.of_list_unique _ _ _ _ ?_
      rw [trG_names]
      intro hmem
      obtain ⟨n, hn, he⟩ := List.mem_map.mp hmem
      exact hfree (hinj he ▸ hn)
    obtain ⟨b, hb, hfb⟩ := (Genv.find_def_symbol _).mp hmap
    exact ⟨b, hb, Genv.find_funct_ptr_iff.mpr hfb⟩

/-- The driver's converter on a checked unit. It succeeds and installs
    every function. No assumption on the output or on a validator. -/
theorem convert_unit (h : scalarProgram p)
    (init : Env.Initial) (hi : (Env.initial_declarations init).all Direct.prototype)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st' Γ F, C2C.convertProgramWithDebugEvents init C2C.process_pragma events p st d =
        .ok ((tp, st'), d.reset) ∧ Installed p tp Γ F ∧
          ∃ i, i.name = "main" ∧ (i, (.IInt, [])) ∈ Γ := by
  obtain ⟨st₀, he, hf, ha₀⟩ := replay_state events st d
  let st₁ := { st₀ with
                reserved_registers := [], stringNum := 0, decl_atom := C2C.emptyAtoms,
                stringTable := {}, wstringTable := {} }
  have hp := h
  simp only [scalarProgram, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨hshape, _⟩, hitem⟩, _⟩ := hp
  obtain ⟨Γ, hs, hnames, _⟩ := shape_sigs hshape
  have hinit : ∀ g ∈ Env.initial_declarations init, item g := fun g hg =>
    prototype_item (List.all_eq_true.mp hi g hg)
  obtain ⟨q, l, hc, hq⟩ := cleanup_unit (p := Env.initial_declarations init ++ p)
    (fun g hg => (List.mem_append.mp hg).elim (hinit g) (hitem g))
    (by rw [names_append, names_prototypes hi, sigs_names hs]; exact hnames) st₁ d.reset
  obtain ⟨x, y, rfl, hx, hy⟩ := hq.split
  obtain ⟨tp, st', Γ, F, hafter, hT⟩ := afterCleanup_unit h
    (fun g hg => hinit g (hx.mem g hg).1) (by rw [hx.names, names_prototypes hi])
    (fun id ⟨f, l, hf, hid⟩ => ⟨f, l, List.mem_append_right _ hf, hid⟩) hy
    { st₁ with currentLocation := l }
    ⟨by dsimp only [st₁]; rw [hf, hname], rfl, rfl⟩ (by dsimp only [st₁]; rw [ha₀]; exact ha)
    d.reset rfl
  refine ⟨tp, st', Γ, F, ?_, hT⟩
  unfold C2C.convertProgramWithDebugEvents
  rw [bind_ok he]
  change (C2C.cleanupGlobals (Env.initial_declarations init ++ p)
    >>= Direct.afterCleanup C2C.process_pragma) st₁ d.reset = _
  erw [bind_ok hc]
  exact hafter

/-- Goal of this file for the state in which the driver runs C2C. -/
theorem convertScalars_correct [ExternalCalls] {r : Int32} (hp : scalarProgram p)
    (hv : CSemantics.Scalars.Returns p r) (events : List Unblock.DebugEvent) (st : C2C.State)
    (ha : st.atoms = {}) (hname : st.flags.main_function_name = "main")
    (d : Diagnostics.DiagState) :
    ∃ tp st' Γ F, C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
        events p st d = .ok ((tp, st'), d.reset) ∧ Installed p tp Γ F ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨tp, st', Γ, F, hc, hT, hmain⟩ := convert_unit hp _ driver_prototypes events st
    (by rw [ha]; exact Regular.empty) hname d
  exact ⟨tp, st', Γ, F, hc, hT, hT.behaviors hmain hv⟩

end LCC.Cfrontend.C2CProof.Scalars
