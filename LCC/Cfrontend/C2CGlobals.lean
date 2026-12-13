/-
  Translation of a cleaned declaration prefix followed by a closed main.
-/
import LCC.Cfrontend.C2CCleanup

namespace LCC.Cfrontend.C2CProof.Direct
open Cparser Ctypes Csyntax C2C

variable {s : C.stmt} {u : statement} {last : C.location}

theorem composite_function (env : Env.t) (fd : C.fundef) (loc : C.location)
    (xs : C.program) (hp : xs.all prototype) (st : C2C.State) (d : Diagnostics.DiagState) :
    convertCompositedefs env [] (xs ++ [⟨.Gfundef fd, loc⟩]) st d =
      .ok (([], { st with currentLocation := loc }), d) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    specialize ih hp.2 { st with currentLocation := x.gloc }
    rcases prototype_cases hp.1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;>
      exact ih

theorem composite_prototypes (env : Env.t) (stamp : Nat) (loc : C.location)
    (xs : C.program) (hp : xs.all prototype) (st : C2C.State) (d : Diagnostics.DiagState) :
    convertCompositedefs env [] (xs ++ unit stamp loc s) st d =
      .ok (([], { st with currentLocation := loc }), d) :=
  composite_function env (main stamp s) loc xs hp st d

/-- Run an initial list of external declarations, leaving an unrestricted
    suffix to the caller. Any property of the atom table preserved by
    intern_string survives the prefix. -/
theorem prefix_conversion (P : Atoms.Table → Prop)
    (preserve : ∀ t name, P t → P (Atoms.intern_string t name).2)
    (env : Env.t) (hook : PragmaHook) (ys xs : C.program) (hp : xs.all prototype)
    (acc : List (Ident × C2C.globdef)) (hf : FunctionsOnly acc)
    (st : C2C.State) (hr : Ready st) (ha : P st.atoms) (d : Diagnostics.DiagState) :
    ∃ acc' st', convertGlobdecls hook env acc (xs ++ ys) st d =
        convertGlobdecls hook env acc' ys st' d ∧
      FunctionsOnly acc' ∧ Ready st' ∧ P st'.atoms := by
  induction xs generalizing acc st with
  | nil => exact ⟨_, _, rfl, hf, hr, ha⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rcases prototype_cases hp.1 with
      ⟨tyId, ty, loc', rfl⟩ | ⟨name, ret, args, va, attr, loc', rfl, hret, hargs⟩
    · exact ih hp.2 acc hf { st with currentLocation := loc' } ⟨hr.name, hr.strings, hr.wstrings⟩ ha
    · let st₀ := { st with currentLocation := loc' }
      obtain ⟨id, f, hc⟩ := convertFundecl_simple env name ret args va attr hret hargs st₀ d
      let st₁ := { st₀ with atoms := (Atoms.intern_string st₀.atoms name.name).2 }
      have hf' : FunctionsOnly ((id, .Gfun f) :: acc) := by
        intro x v
        simp [hf x v]
      obtain ⟨defs, st', he, rest⟩ := ih hp.2 _ hf' st₁ ⟨hr.name, hr.strings, hr.wstrings⟩
        (preserve _ name.name ha)
      refine ⟨defs, st', ?_, rest⟩
      change (convertFundecl env (.mk .Storage_extern name (.TFun ret (some args) va attr) none)
        >>= fun g => convertGlobdecls hook env (g :: acc) (xs ++ ys)) st₀ d = _
      rw [bind_ok hc]
      exact he

theorem global_prototypes (h : StmtCorrect s u last) (env : Env.t) (hook : PragmaHook)
    (stamp : Nat) (loc : C.location) (xs : C.program) (hp : xs.all prototype)
    (acc : List (Ident × C2C.globdef)) (hf : FunctionsOnly acc)
    (st : C2C.State) (hr : Ready st) (d : Diagnostics.DiagState) :
    ∃ defs id st', convertGlobdecls hook env acc (xs ++ unit stamp loc s) st d =
        .ok ((defs ++ [(id, .Gfun (.Internal (entry u)))], st'), d) ∧
      FunctionsOnly defs ∧ Atoms.lookup st'.atoms "main" = some id ∧ Ready st' := by
  obtain ⟨acc', st', hpref, hf', hr', _⟩ := prefix_conversion (fun _ => True)
    (fun _ _ _ => trivial) env hook (unit stamp loc s) xs hp acc hf st hr trivial d
  rw [hpref]
  let st₀ := { st' with currentLocation := loc }
  obtain ⟨st'', hc, ha, hfl, hs, hw⟩ := h.convertMain stamp loc env st₀ d
  let id := (Atoms.intern_string st₀.atoms "main").1
  refine ⟨acc'.reverse, id, st'', ?_, ?_, ?_, ?_⟩
  · change (convertFundef loc env (main stamp s) >>= fun g =>
      convertGlobdecls hook env (g :: acc') []) st₀ d = _
    rw [bind_ok hc]
    simp only [convertGlobdecls, List.reverse_cons]
    rfl
  · intro x v
    simpa only [List.mem_reverse] using hf' x v
  · rw [ha]
    exact intern_lookup _ _
  · exact ⟨by rw [hfl]; exact hr'.name, hs.trans hr'.strings, hw.trans hr'.wstrings⟩

theorem afterCleanup_correct (h : StmtCorrect s u last) (hook : PragmaHook)
    (stamp : Nat) (loc : C.location) (xs : C.program) (hp : xs.all prototype)
    (st : C2C.State) (hr : Ready st) (d : Diagnostics.DiagState) (hd : d.num_errors = 0) :
    ∃ p st' defs, afterCleanup hook (xs ++ unit stamp loc s) st d = .ok ((p, st'), d) ∧
      FunctionsOnly defs ∧ p.prog_defs = defs ++ [(p.prog_main, .Gfun (.Internal (entry u)))] := by
  let pgm := xs ++ unit stamp loc s
  let env := translEnv Env.empty pgm
  have hc := composite_prototypes (s := s) env stamp loc xs hp st d
  let st₀ := { st with currentLocation := loc, comp_env := PTree.empty composite }
  obtain ⟨pre, id, st', hg, hf, hl, hr'⟩ := global_prototypes h env hook stamp loc xs hp []
    (by simp [FunctionsOnly]) st₀ ⟨hr.name, hr.strings, hr.wstrings⟩ d
  obtain ⟨defs, p, st'', he, hfun, hp'⟩ := assemble id (.Gfun (.Internal (entry u))) st'
    d hd pre hf hl hr'.name hr'.strings hr'.wstrings
  refine ⟨p, st'', defs, ?_, hfun, hp'⟩
  unfold afterCleanup
  rw [bind_ok hc]
  change (convertGlobdecls hook env [] pgm >>= finish) st₀ d = _
  rw [bind_ok hg]
  exact he

end LCC.Cfrontend.C2CProof.Direct
