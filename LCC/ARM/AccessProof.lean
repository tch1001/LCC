/- Memory instructions in the ARM Mach-to-assembly simulation. -/
import LCC.ARM.AddressProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef}
  {s : List Mach.Stackframe} {ms : Mach.regset} {rs : Regset}
  {fb : Block} {c : Mach.Code} {m m' : Mem} {sp a v : Val}
  {addr : Addressing} {args : List Mreg} {r : Mreg} {ext : ExternalCall}
  {k tc : Code} {tf : Asm.Function} {chunk : MemoryChunk}
  {base : Ireg} {ofs : Ptrofs} {ty : Typ}

theorem loadind_ready (ext : ExternalCall) (sp' : Val)
    (hbase : rs (IR base) = sp')
    (ld : Mach.load_stack cfg m sp' ty ofs = some v)
    (tr : loadind cfg base ofs ty r k = .ok tc)
    (atc : AtCode te fb tf rs tc) :
    Ready cfg te fb tf ext rs m k (Val.offset_ptr sp' ofs) (Load cfg te tf m (chunk_of_type ty) r) := by
  have eq : Val.add (rs (IR base)) (Vint ofs) = Val.offset_ptr sp' ofs := by
    rw [hbase]
    cases sp' <;> first | rfl | contradiction
  cases ty <;> cases h : preg_of r <;> simp only [loadind,h] at tr <;> try contradiction
  all_goals
    cases tr
    apply indexed_ready ext base ofs atc eq
    intro b n mid
    rw [Load, h]; exact ⟨rfl,rfl⟩

theorem storeind_ready (ext : ExternalCall)
    (ag : Agree ms sp rs) (st : Mach.store_stack cfg m sp ty ofs v = some m')
    (tr : storeind cfg r SP ofs ty k = .ok tc)
    (atc : AtCode te fb tf rs tc) :
    Ready cfg te fb tf ext rs m k (Val.offset_ptr sp ofs) (Store cfg te tf m (chunk_of_type ty) r) := by
  have eq : Val.add (rs (IR SP)) (Vint ofs) = Val.offset_ptr sp ofs := by
    rw [ag.stack]
    cases sp <;> first | rfl | contradiction
  cases ty <;> cases h : preg_of r <;> simp only [storeind,h] at tr <;> try contradiction
  all_goals
    cases tr
    apply indexed_ready ext SP ofs atc eq
    intro b n mid
    rw [Store, h]; exact ⟨rfl,rfl⟩

theorem Ready.load (h : Ready cfg te fb tf ext rs m k a (Load cfg te tf m chunk r))
    (ld : Memory.loadv cfg chunk m a = some v) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧ AtCode te fb tf out k ∧
      out (preg_of r) = v ∧
      ∀ t, t ≠ preg_of r → t ≠ IR RA → if_preg t = true → out t = rs t := by
  obtain ⟨mid, i, steps, pc, keep, ok, instr⟩ := h
  have e : exec_instr cfg te.symbols tf i mid m =
      some ⟨nextinstr (set mid (preg_of r) v), m⟩ := by
    rw [instr]; simp [exec_load, ld]
  refine ⟨_, steps.then_progress (.cons (pc.calm m ok) (pc.step (cfg := cfg) e ext) (.refl _)), pc.next ?_, ?_, ?_⟩
  · rw [nextinstr, set_same, set_other _ _ _ _ (Ne.symm (preg_of_data r).1)]
  · rw [nextinstr, set_other _ _ _ _ (preg_of_data r).1, set_same]
  · intro t ne nr ok
    have hp : t ≠ PC := by intro he; subst t; contradiction
    rw [nextinstr, set_other _ _ _ _ hp, set_other _ _ _ _ ne, keep _ nr ok]

theorem Agree.write {out : Regset} (ag : Agree ms sp rs) (res : out (preg_of r) = v)
    (keep : ∀ t, t ≠ preg_of r → t ≠ IR RA → if_preg t = true → out t = rs t) :
    Agree (Mach.Regmap.set r v ms) sp out := by
  constructor
  · exact (keep (IR SP) (Ne.symm (preg_of_data r).2.1) (by decide) rfl).trans ag.stack
  · intro t
    by_cases he : t = r
    · subst t; exact .inr (by simp [Mach.Regmap.set,res])
    rw [keep _ (fun e => he (preg_of_injective e)) (preg_of_data t).2.2.1 (by cases t <;> rfl)]
    simpa only [Mach.Regmap.set, he, ↓reduceIte] using ag.data t

theorem Ready.store (h : Ready cfg te fb tf ext rs m k a (Store cfg te tf m chunk r))
    (ag : Agree ms sp rs)
    (st : Memory.storev cfg chunk m a (rs (preg_of r)) = some m') :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m'⟩ ∧ AtCode te fb tf out k ∧
      Agree ms sp out ∧ out (IR IR12) = rs (IR IR12) := by
  obtain ⟨mid, i, steps, pc, keep, ok, instr⟩ := h
  have e : exec_instr cfg te.symbols tf i mid m = some ⟨nextinstr mid,m'⟩ := by
    rw [instr, exec_store, keep _ (preg_of_data r).2.2.1 (by cases r <;> rfl),
      st]
    rfl
  refine ⟨_, steps.then_progress (.cons (pc.calm m ok) (pc.step (cfg := cfg) e ext) (.refl _)), pc.next rfl,
    ⟨(keep (IR SP) (by decide) rfl).trans ag.stack, ?_⟩, keep _ (by decide) rfl⟩
  intro t
  rw [nextinstr, set_other _ _ _ _ (preg_of_data t).1,
    keep _ (preg_of_data t).2.2.1 (by cases t <;> rfl)]
  exact ag.data t

theorem exec_Mload (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mload chunk addr args r :: c) ms m) ⟨rs,m⟩)
    (ev : eval_addressing sp addr (Mach.reglist ms args) = some a)
    (ld : Memory.loadv cfg chunk m a = some v) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp c (Mach.Regmap.set r v ms) m) ⟨out,m⟩ := by
  cases hm with
  | state stack find tr body pc ag _ =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    obtain ⟨out, run, pc', res, keep⟩ := (transl_load_ready ext ag ev ld gen pc).load ld
    exact ⟨out, run, .state stack find tr hk pc' (ag.write res keep) (by intro h; contradiction)⟩

theorem exec_Mgetstack (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mgetstack ofs ty r :: c) ms m) ⟨rs,m⟩)
    (ld : Mach.load_stack cfg m sp ty ofs = some v) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp c (Mach.Regmap.set r v ms) m) ⟨out,m⟩ := by
  cases hm with
  | state stack find tr body pc ag _ =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    obtain ⟨out, run, pc', res, keep⟩ := (loadind_ready ext sp ag.stack ld gen pc).load ld
    exact ⟨out, run, .state stack find tr hk pc' (ag.write res keep) (by intro h; contradiction)⟩

theorem exec_Mstore (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mstore chunk addr args r :: c) ms m) ⟨rs,m⟩)
    (ev : eval_addressing sp addr (Mach.reglist ms args) = some a)
    (st : Memory.storev cfg chunk m a (rs (preg_of r)) = some m') :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m'⟩ ∧
      Match cfg ge te (.State s fb sp c ms m') ⟨out,m'⟩ := by
  cases hm with
  | state stack find tr body pc ag _ =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    obtain ⟨out, run, pc', ag', _⟩ := (transl_store_ready ext ag ev st gen pc).store ag st
    exact ⟨out, run, .state stack find tr hk pc' ag' (by intro h; contradiction)⟩

theorem exec_Msetstack (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Msetstack r ofs ty :: c) ms m) ⟨rs,m⟩)
    (st : Mach.store_stack cfg m sp ty ofs (rs (preg_of r)) = some m') :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m'⟩ ∧
      Match cfg ge te (.State s fb sp c ms m') ⟨out,m'⟩ := by
  cases hm with
  | state stack find tr body pc ag parent =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    obtain ⟨out, run, pc', ag', keep⟩ := (storeind_ready ext ag st gen pc).store ag st
    exact ⟨out, run, .state stack find tr hk pc' ag' (fun h => keep.trans (parent h))⟩

theorem exec_Mgetparam {f : Mach.Function} (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mgetparam ofs ty r :: c) ms m) ⟨rs,m⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (link : Mach.load_stack cfg m sp Tptr f.fn_link_ofs = some (Mach.parent_sp s))
    (ld : Mach.load_stack cfg m (Mach.parent_sp s) ty ofs = some v) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧ Match cfg ge te
      (.State s fb sp c (Mach.Regmap.set r v
        (Mach.Regmap.set temp_for_parent_frame Vundef ms)) m) ⟨out,m⟩ := by
  cases hm with
  | @state _ _ _ _ _ _ _ _ tf _ ep stack hf tr body pc ag parent =>
    rw [find] at hf
    cases hf
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    simp only [transl_instr] at gen
    obtain ⟨code, hcode, gen'⟩ := Res.bind_inversion gen
    cases gen'
    have head : ∃ mid, Quiet cfg te ext ⟨rs,m⟩ ⟨mid,m⟩ ∧ AtCode te fb tf mid code ∧
        mid (IR IR12) = Mach.parent_sp s ∧ Agree (Mach.Regmap.set .R12 Vundef ms) sp mid := by
      have aux (mid : Regset)
          (keep : ∀ t, t ≠ IR RA → t ≠ IR IR12 → if_preg t = true → mid t = rs t) :
          Agree (Mach.Regmap.set .R12 Vundef ms) sp mid := by
        refine ⟨(keep (IR SP) (by decide) (by decide) rfl).trans ag.stack, ?_⟩
        intro t
        by_cases h : t = .R12
        · subst t; exact .inl rfl
        have ne : preg_of t ≠ IR IR12 := fun e => h (preg_of_injective (a₂ := .R12) e)
        rw [keep _ (preg_of_data t).2.2.1 ne (by cases t <;> rfl)]
        simpa only [Mach.Regmap.set, h, ↓reduceIte] using ag.data t
      cases ep
      · have hl : Memory.loadv cfg .Mint32 m (Val.add (rs (IR SP)) (Vint f.fn_link_ofs)) =
            some (Mach.parent_sp s) := by
          rw [ag.stack]
          cases sp <;> first | contradiction | exact link
        obtain ⟨mid, steps, atc, result, keep⟩ :=
          loadind_int_steps SP IR12 (Mach.parent_sp s) ext pc hl
        exact ⟨mid, steps, atc, result, aux mid keep⟩
      · exact ⟨rs, .refl _, pc, parent rfl, aux rs (fun _ _ _ _ => rfl)⟩
    obtain ⟨mid, steps, atc, result, ag'⟩ := head
    obtain ⟨out, run, pc', res, keep⟩ :=
      (loadind_ready ext _ result ld hcode atc).load ld
    refine ⟨out, steps.then_progress run, .state stack find tr hk pc' (ag'.write res keep) ?_⟩
    intro h
    simp [it1_is_parent] at h
    exact (keep (IR IR12) (fun e => h (preg_of_injective (a₂ := .R12) e.symm))
      (by decide) rfl).trans result

end LCC.ARM.Asmgen
