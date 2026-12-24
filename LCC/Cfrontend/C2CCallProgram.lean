/-
  The driver's conversion of a whole unit of int functions. All functions
  are installed under the atoms of their names, and every Csem behaviour
  of the result is termination with the typed value. Both follow from the
  syntactic check of the unit and the typed evaluation alone.
-/
import LCC.Cparser.CallBigstep
import LCC.Cparser.CallConservative
import LCC.Cfrontend.C2CCallUnit

namespace LCC.Cfrontend.C2CProof.Calls
open Cparser Cparser.CSemantics Ctypes Csyntax Cop Csem Direct Driver.FrontendHook
open Cparser.CSemantics.Calls hiding intTy
open private strings_empty add_helpers close_eq from LCC.Cfrontend.C2CDirectProgram

/-- The functions converted so far, latest first, and their signatures
    and atoms as seen by the functions which follow. -/
abbrev sigsOf (T : List Entry) : Sigs :=
  T.map fun x => (x.source.fd_name, x.source.fd_params.length)

abbrev atomsOf (T : List Entry) : Scope := T.map fun x => (x.source.fd_name, x.atom)

/-- The accumulator has the definition of x, and nothing which comes later
    in the unit has the same atom. -/
def Defines (acc : List (Ident × C2C.globdef)) (x : Entry) : Prop :=
  ∃ l₁ l₂, acc = l₁ ++ (x.atom, .Gfun (.Internal x.target)) :: l₂ ∧ x.atom ∉ l₁.map Prod.fst

structure Built (T : List Entry) (acc : List (Ident × C2C.globdef)) (st : C2C.State) : Prop where
  regular : Regular st.atoms
  named : Named (atomsOf T) st
  names : ((sigsOf T).map fun p => p.1.name).Nodup
  code : ∀ x ∈ T, Converted x.sigs x.atoms x.source x.target
  scope : ∀ x ∈ T, ∀ id n i, (id, n) ∈ x.sigs → (id, i) ∈ x.atoms →
    ∃ y ∈ T, y.source.fd_name = id ∧ y.atom = i ∧ y.source.fd_params.length = n
  defines : ∀ x ∈ T, Defines acc x
  functions : FunctionsOnly acc

variable {T : List Entry} {acc : List (Ident × C2C.globdef)} {st st' : C2C.State}

theorem entry_unique (h : ((sigsOf T).map fun p => p.1.name).Nodup) {x y : Entry}
    (hx : x ∈ T) (hy : y ∈ T) (he : x.source.fd_name.name = y.source.fd_name.name) : x = y := by
  induction T with
  | nil => contradiction
  | cons z T ih =>
    simp only [sigsOf, List.map_cons, List.nodup_cons, List.map_map] at h
    have out : ∀ w ∈ T, z.source.fd_name.name ≠ w.source.fd_name.name := fun w hw he =>
      h.1 (List.mem_map.mpr ⟨w, hw, he.symm⟩)
    rcases List.mem_cons.mp hx with ex | hx <;> rcases List.mem_cons.mp hy with ey | hy
    · rw [ex, ey]
    · exact (out y hy (ex ▸ he)).elim
    · exact (out x hx (ey ▸ he.symm)).elim
    · exact ih (by simpa only [sigsOf, List.map_map] using h.2) hx hy

theorem fresh_entry {id : C.ident} (h : fresh (sigsOf T) id) {x : Entry} (hx : x ∈ T) :
    x.source.fd_name.name ≠ id.name := by
  have := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  simp only [Bool.and_eq_true, bne_iff_ne] at this
  exact this.1

/-- A definition for a new name keeps the earlier ones visible. -/
theorem Built.shadow (h : Built T acc st) (hk : ∀ s i, Atoms.lookup st.atoms s = some i →
      Atoms.lookup st'.atoms s = some i) (hr : Regular st'.atoms) {id : C.ident} {i : Ident}
    (hf : fresh (sigsOf T) id) (hi : Atoms.lookup st'.atoms id.name = some i) (gd : C2C.globdef) :
    ∀ x ∈ T, Defines ((i, gd) :: acc) x := by
  intro x hx
  obtain ⟨l₁, l₂, rfl, hn⟩ := h.defines x hx
  refine ⟨(i, gd) :: l₁, l₂, rfl, ?_⟩
  simp only [List.map_cons, List.mem_cons, not_or]
  refine ⟨?_, hn⟩
  rintro rfl
  have := h.named _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  exact fresh_entry hf hx (hr.unique _ _ _ (hk _ _ this) hi)

theorem Built.atLoc (h : Built T acc st) (l : C.location) :
    Built T acc { st with currentLocation := l } :=
  ⟨h.regular, h.named, h.names, h.code, h.scope, h.defines, h.functions⟩

theorem prototype_convert (env : Env.t) (name : C.ident) (ret : C.typ)
    (args : List (C.ident × C.typ)) (va : Bool) (attr : C.attributes)
    (hr : simpleType ret) (ha : args.all (fun x => simpleType x.2))
    (st : C2C.State) (d : Diagnostics.DiagState) :
    ∃ f, C2C.convertFundecl env
      (.mk .Storage_extern name (.TFun ret (some args) va attr) none) st d =
        .ok ((((Atoms.intern_string st.atoms name.name).1, .Gfun f),
          { st with atoms := (Atoms.intern_string st.atoms name.name).2 }), d) := by
  obtain ⟨x, xs, cc, hx⟩ := simple_function env ret args va attr hr ha
  unfold C2C.convertFundecl
  dsimp only [C.decl.ty, C.decl.id]
  rw [hx]
  exact ⟨_, rfl⟩

theorem globdecls_unit (env : Env.t) (hook : C2C.PragmaHook) (p : C.program)
    (h : unitCheck (sigsOf T) p) (hb : Built T acc st) (d : Diagnostics.DiagState) :
    ∃ T' acc' st', C2C.convertGlobdecls hook env acc p st d = .ok ((acc'.reverse, st'), d) ∧
      Built T' acc' st' ∧ Step st st' ∧
      T'.map Entry.source = ((functions p).map Prod.snd).reverse ++ T.map Entry.source := by
  induction p generalizing T acc st with
  | nil =>
    refine ⟨T, acc, st, ?_, hb, .refl st, rfl⟩
    rw [C2C.convertGlobdecls]
    rfl
  | cons g gs ih =>
    rcases unit_cons h with ⟨f, loc, rfl, hf, hfun, h⟩ | ⟨id, ty, loc, rfl, h⟩ |
      ⟨name, ret, args, va, attr, loc, rfl, hret, hargs, hf, h⟩
    · let st₀ := { st with currentLocation := loc }
      obtain ⟨i, g, st₁, hc, hconv, hn, hr, hs⟩ := function_convert (Φ := atomsOf T) hfun (by
        intro id n hm
        rcases List.mem_cons.mp hm with hm | hm
        · exact .inl (congrArg Prod.fst hm)
        · obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
          cases he
          exact .inr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩⟩) loc env st₀ d hb.regular hb.named
      let x : Entry := ⟨f, i, g, (f.fd_name, f.fd_params.length) :: sigsOf T,
        (f.fd_name, i) :: atomsOf T⟩
      have names : ((sigsOf (x :: T)).map fun p => p.1.name).Nodup := by
        simp only [sigsOf, List.map_cons, List.nodup_cons]
        refine ⟨?_, hb.names⟩
        intro hm
        simp only [List.map_map, List.mem_map] at hm
        obtain ⟨y, hy, he⟩ := hm
        exact fresh_entry hf hy he
      have built : Built (x :: T) ((i, .Gfun (.Internal g)) :: acc) st₁ := by
        refine ⟨hr, hn, names, ?_, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hconv
          · exact hb.code y hy
        · intro y hy id n j hs hj
          rcases List.mem_cons.mp hy with rfl | hy
          · obtain ⟨u, hu, he⟩ := List.mem_map.mp (show (id, n) ∈ sigsOf (x :: T) from hs)
            obtain ⟨w, hw, he'⟩ := List.mem_map.mp (show (id, j) ∈ atomsOf (x :: T) from hj)
            cases he
            have huw := entry_unique names hw hu (by
              rw [show w.source.fd_name = u.source.fd_name from congrArg Prod.fst he'])
            subst huw
            exact ⟨w, hw, rfl, congrArg Prod.snd he', rfl⟩
          · obtain ⟨z, hz, hh⟩ := hb.scope y hy id n j hs hj
            exact ⟨z, .tail _ hz, hh⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨[], acc, rfl, by simp⟩
          · exact hb.shadow hs.keep hr hf (hn _ _ (.head _)) _ y hy
        · intro y v
          simp [hb.functions y v]
      obtain ⟨T', acc', st', he, hb', hs', hT⟩ := ih (T := x :: T) h built
      refine ⟨T', acc', st', ?_, hb', ?_, ?_⟩
      · change (C2C.convertFundef loc env f >>= fun g =>
          C2C.convertGlobdecls hook env (g :: acc) gs) st₀ d = _
        rw [bind_ok hc]
        exact he
      · exact ⟨(hs.trans hs').flags, (hs.trans hs').strings, (hs.trans hs').wstrings,
          (hs.trans hs').keep⟩
      · rw [hT]
        simp [functions, x]
    · obtain ⟨T', acc', st', he, hb', hs', hT⟩ := ih h (hb.atLoc loc)
      refine ⟨T', acc', st', he, hb', ⟨hs'.flags, hs'.strings, hs'.wstrings, hs'.keep⟩, ?_⟩
      rw [hT]
      simp [functions]
    · let st₀ := { st with currentLocation := loc }
      obtain ⟨f, hc⟩ := prototype_convert env name ret args va attr hret hargs st₀ d
      let i := (Atoms.intern_string st₀.atoms name.name).1
      let st₁ := { st₀ with atoms := (Atoms.intern_string st₀.atoms name.name).2 }
      have hr : Regular st₁.atoms := hb.regular.intern _
      have keep : ∀ s i, Atoms.lookup st.atoms s = some i → Atoms.lookup st₁.atoms s = some i :=
        fun _ _ h => intern_preserve h _
      have built : Built T ((i, .Gfun f) :: acc) st₁ := by
        refine ⟨hr, fun id i hi => keep _ _ (hb.named id i hi), hb.names, hb.code, hb.scope,
          hb.shadow keep hr hf (intern_lookup _ _) _, ?_⟩
        intro y v
        simp [hb.functions y v]
      obtain ⟨T', acc', st', he, hb', hs', hT⟩ := ih h built
      refine ⟨T', acc', st', ?_, hb', ⟨hs'.flags, hs'.strings, hs'.wstrings,
        fun s i hi => hs'.keep s i (keep s i hi)⟩, ?_⟩
      · change (C2C.convertFundecl env (.mk .Storage_extern name (.TFun ret (some args) va attr) none)
          >>= fun g => C2C.convertGlobdecls hook env (g :: acc) gs) st₀ d = _
        rw [bind_ok hc]
        exact he
      · rw [hT]
        simp [functions]

/-! ## The complete converter -/

theorem finish_unit (gl : List (Ident × C2C.globdef)) (hg : FunctionsOnly gl) (id : Ident)
    (st : C2C.State) (d : Diagnostics.DiagState) (hd : d.num_errors = 0)
    (hmain : Atoms.lookup st.atoms "main" = some id)
    (hflags : st.flags.main_function_name = "main")
    (hs : st.stringTable = {}) (hw : st.wstringTable = {}) :
    ∃ defs p st', finish gl st d = .ok ((p, st'), d) ∧ FunctionsOnly p.prog_defs ∧
      p.prog_defs = defs ++ gl ∧ p.prog_main = id := by
  obtain ⟨st₁, hstr, ha, hf⟩ := strings_empty gl st d hs hw
  obtain ⟨defs, st₂, hdefs, hfun, hlookup, hflags₂⟩ :=
    add_helpers gl st₁ id d (by rw [ha]; exact hmain)
  have hfl : st₂.flags.main_function_name = "main" := by rw [hflags₂, hf]; exact hflags
  let st' := { st₂ with comp_env := PTree.empty composite }
  let p : Csyntax.program :=
    { prog_defs := defs ++ gl, prog_main := id,
      prog_public := C2C.public_globals st₂.decl_atom (defs ++ gl),
      prog_types := [], prog_comp_env := PTree.empty composite, prog_comp_env_eq := rfl }
  refine ⟨defs, p, st', ?_, ?_, rfl, rfl⟩
  · unfold finish
    rw [bind_ok hstr, bind_ok hdefs]
    exact close_eq (defs ++ gl) st₂ id d hd hfl (intern_known hlookup)
  · intro x v
    simp [p, hfun x v, hg x v]

/-- What the conversion of a unit establishes about its output. The table
    lists the functions of the source, latest first. -/
structure Installed (p : C.program) (tp : Csyntax.program) (T : List Entry) : Prop where
  linkage : Linkage (globalenv tp) (functions p) T
  sources : T.map Entry.source = ((functions p).map Prod.snd).reverse
  main : ∀ x ∈ T, x.source.fd_name.name = "main" → x.atom = tp.prog_main
  memory : ∃ m, Genv.init_mem (program_of_program tp) = some m

theorem defines_symbol {tp : Csyntax.program} {defs : List (Ident × C2C.globdef)} {x : Entry}
    (hd : tp.prog_defs = defs ++ acc.reverse) (hx : Defines acc x) :
    ∃ b, Genv.find_symbol (globalenv tp).genv_genv x.atom = some b ∧
      Genv.find_funct_ptr (globalenv tp).genv_genv b = some (.Internal x.target) := by
  obtain ⟨l₁, l₂, rfl, hn⟩ := hx
  have hmap : PTree.get x.atom (prog_defmap (program_of_program tp)) =
      some (.Gfun (.Internal x.target)) := by
    unfold prog_defmap
    change PTree.get x.atom (PTree.of_list tp.prog_defs) = _
    rw [hd, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      ← List.append_assoc]
    refine PTree.of_list_unique _ _ _ _ ?_
    rw [List.map_reverse, List.mem_reverse]
    exact hn
  obtain ⟨b, hb, hf⟩ := (Genv.find_def_symbol _).mp hmap
  exact ⟨b, hb, Genv.find_funct_ptr_iff.mpr hf⟩

theorem memory_unit {tp : Csyntax.program} (h : FunctionsOnly tp.prog_defs) :
    ∃ m, Genv.init_mem (program_of_program tp) = some m :=
  Genv.init_mem_exists (program_of_program tp) fun id v hv => (h id v hv).elim

/-- The passes after clean-up. -/
theorem afterCleanup_unit {q : C.program} (hq : unitCheck [] q)
    (hm : ∃ f ∈ (functions q).map Prod.snd, f.fd_name.name = "main")
    (st : C2C.State) (hr : Direct.Ready st) (ha : Regular st.atoms)
    (d : Diagnostics.DiagState) (hd : d.num_errors = 0) :
    ∃ tp st' T, Direct.afterCleanup C2C.process_pragma q st d = .ok ((tp, st'), d) ∧
      Installed q tp T := by
  let env := C2C.translEnv Env.empty q
  obtain ⟨l, hc⟩ := composite_unit env hq st d
  let st₀ := { st with currentLocation := l, comp_env := PTree.empty composite }
  obtain ⟨T, acc, st₁, hg, hb, hs, hT⟩ := globdecls_unit (T := []) (acc := []) (st := st₀) env
    C2C.process_pragma q hq
    ⟨ha, nofun, .nil, nofun, nofun, nofun, by simp [FunctionsOnly]⟩ d
  rw [List.map_nil, List.append_nil] at hT
  have mem : ∀ f, f ∈ (functions q).map Prod.snd → ∃ x ∈ T, x.source = f := by
    intro f hf
    have : f ∈ T.map Entry.source := by rw [hT]; exact List.mem_reverse.mpr hf
    obtain ⟨x, hx, he⟩ := List.mem_map.mp this
    exact ⟨x, hx, he⟩
  obtain ⟨f, hf, hname⟩ := hm
  obtain ⟨x, hx, rfl⟩ := mem f hf
  have atoms : ∀ y ∈ T, Atoms.lookup st₁.atoms y.source.fd_name.name = some y.atom :=
    fun y hy => hb.named _ _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
  have hmain : Atoms.lookup st₁.atoms "main" = some x.atom := by rw [← hname]; exact atoms x hx
  have hfun : FunctionsOnly acc.reverse := by
    intro i v
    simpa only [List.mem_reverse] using hb.functions i v
  obtain ⟨defs, tp, st', hfin, hall, hdefs, hpm⟩ := finish_unit acc.reverse hfun x.atom st₁ d hd
    hmain (by rw [hs.flags]; exact hr.name) (hs.strings.trans hr.strings)
    (hs.wstrings.trans hr.wstrings)
  refine ⟨tp, st', T, ?_, ⟨hb.code, fun y hy => defines_symbol hdefs (hb.defines y hy), ?_,
    hb.scope⟩, hT, ?_, memory_unit hall⟩
  · unfold Direct.afterCleanup
    erw [bind_ok hc]
    change (C2C.convertGlobdecls C2C.process_pragma env [] q >>= finish) st₀ d = _
    rw [bind_ok hg]
    exact hfin
  · intro y hy
    obtain ⟨huf, _, hstamps⟩ := unit_functions hq
    have : y.source ∈ (functions q).map Prod.snd := by
      rw [← List.mem_reverse, ← hT]
      exact List.mem_map.mpr ⟨y, hy, rfl⟩
    obtain ⟨⟨s, f⟩, hsf, he⟩ := List.mem_map.mp this
    obtain rfl : f = y.source := he
    rw [← (huf _ _ hsf).1]
    exact lookup_of_mem hstamps hsf
  · intro y hy hn
    have := atoms y hy
    rw [hn, hmain] at this
    rw [hpm]
    exact (Option.some.inj this).symm

/-- The driver's converter on a checked unit. It succeeds and installs
    every function. No assumption on the output or on a validator. -/
theorem convert_unit {p : C.program} (h : unitCheck [] p)
    (hm : ∃ f ∈ (functions p).map Prod.snd, f.fd_name.name = "main")
    (init : Env.Initial) (hi : (Env.initial_declarations init).all prototype)
    (events : List Unblock.DebugEvent) (st : C2C.State) (ha : Regular st.atoms)
    (hname : st.flags.main_function_name = "main") (d : Diagnostics.DiagState) :
    ∃ tp st' T, C2C.convertProgramWithDebugEvents init C2C.process_pragma events p st d =
        .ok ((tp, st'), d.reset) ∧ Installed p tp T := by
  obtain ⟨st₀, he, hf, ha₀⟩ := replay_state events st d
  let st₁ := { st₀ with
                reserved_registers := [], stringNum := 0, decl_atom := C2C.emptyAtoms,
                stringTable := {}, wstringTable := {} }
  have hfull := unit_prototypes hi h
  obtain ⟨q, l, hc, hq⟩ := cleanup_unit hfull st₁ d.reset
  have hfuns : functions q = functions p := by
    rw [hq.functions, functions_prototypes hi]
  obtain ⟨tp, st', T, hafter, hT⟩ := afterCleanup_unit (hq.check hfull)
    (by rw [hfuns]; exact hm) { st₁ with currentLocation := l }
    ⟨by dsimp only [st₁]; rw [hf, hname], rfl, rfl⟩ (by dsimp only [st₁]; rw [ha₀]; exact ha)
    d.reset rfl
  refine ⟨tp, st', T, ?_, ?_⟩
  · unfold C2C.convertProgramWithDebugEvents
    rw [bind_ok he]
    change (C2C.cleanupGlobals (Env.initial_declarations init ++ p)
      >>= Direct.afterCleanup C2C.process_pragma) st₁ d.reset = _
    erw [bind_ok hc]
    exact hafter
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hT
    rw [hfuns] at h₁ h₂
    exact ⟨h₁, h₂, h₃, h₄⟩

theorem findMain_mem {p : C.program} {fs : List C.fundef} (h : findMain p = some fs) :
    ∀ f ∈ fs, f ∈ (functions p).map Prod.snd ∧ f.fd_name.name = "main" := by
  fun_induction findMain p generalizing fs
  · cases h; nofun
  · rename_i f loc gs ih
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨fs', hfs, rfl⟩ := h
    intro g hg
    have old : g ∈ fs' → g ∈ (functions (⟨.Gfundef f, loc⟩ :: gs)).map Prod.snd ∧
        g.fd_name.name = "main" := fun hg => by
      obtain ⟨h₁, h₂⟩ := ih hfs g hg
      exact ⟨by simp only [functions, List.map_cons]; exact .tail _ h₁, h₂⟩
    split at hg
    · rename_i hn
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨.head _, eq_of_beq hn⟩
      · exact old hg
    · exact old hg
  · contradiction
  · rename_i ih
    exact ih h
  · contradiction

/-- Every Csem behaviour of an installed unit is silent termination with
    the typed result, in all evaluation orders of all calls. -/
theorem Installed.behaviors [ExternalCalls] {p : C.program} {tp : Csyntax.program}
    {T : List Entry} (h : Installed p tp T) {r : Int32} (hv : CSemantics.Calls.Returns p r) :
    ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  obtain ⟨n, hv⟩ := hv
  unfold runProgram at hv
  simp only [bind, Option.bind_eq_some_iff] at hv
  obtain ⟨fs, hfs, hv⟩ := hv
  split at hv <;> try contradiction
  rename_i f
  obtain ⟨hf, hname⟩ := findMain_mem hfs f (.head _)
  have : f ∈ T.map Entry.source := by rw [h.sources]; exact List.mem_reverse.mpr hf
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
  obtain ⟨m, hm⟩ := h.memory
  obtain ⟨b, hb, hp⟩ := h.linkage.symbol x hx
  have hparams : x.source.fd_params = [] := by
    unfold runFun Calls.enter at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨ρ, ⟨_, _, σ, hσ, _⟩, _⟩ := hv
    cases hps : x.source.fd_params with
    | nil => rfl
    | cons p ps =>
      rw [hps] at hσ
      unfold bindParams at hσ
      split at hσ <;> first | contradiction | (rename_i he; cases he)
  have start : initial_state tp (.Callstate (.Internal x.target) [] .Kstop m) := by
    refine .initial_state_intro b _ m hm (by rw [← h.main x hx hname]; exact hb) hp ?_
    rw [(h.linkage.code x hx).type, hparams]
    rfl
  exact Exits.program start (h.linkage.exits hx hv rfl fun m' _ => .done m')

/-- The syntactic check of a unit. -/
def callProgram (p : C.program) : Bool := unitCheck [] p

/-- Goal of this file for the state in which the driver runs C2C. The
    typed evaluation also provides the unique main. -/
theorem convertCalls_correct [ExternalCalls] {p : C.program} {r : Int32}
    (hp : callProgram p) (hv : CSemantics.Calls.Returns p r)
    (events : List Unblock.DebugEvent) (st : C2C.State)
    (ha : st.atoms = {}) (hname : st.flags.main_function_name = "main")
    (d : Diagnostics.DiagState) :
    ∃ tp st' T, C2C.convertProgramWithDebugEvents initialEnvironment.1 C2C.process_pragma
        events p st d = .ok ((tp, st'), d.reset) ∧ Installed p tp T ∧
      ∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r := by
  have hm : ∃ f ∈ (functions p).map Prod.snd, f.fd_name.name = "main" := by
    obtain ⟨n, hv⟩ := hv
    unfold runProgram at hv
    simp only [bind, Option.bind_eq_some_iff] at hv
    obtain ⟨fs, hfs, hv⟩ := hv
    split at hv <;> try contradiction
    rename_i f
    exact ⟨f, findMain_mem hfs f (.head _)⟩
  obtain ⟨tp, st', T, hc, hT⟩ := convert_unit hp hm _ driver_prototypes events st
    (by rw [ha]; exact Regular.empty) hname d
  exact ⟨tp, st', T, hc, hT, hT.behaviors hv⟩

end LCC.Cfrontend.C2CProof.Calls
