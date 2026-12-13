/- Finite execution preservation for a syntactically specified sublanguage
   of ARM Mach. Both sides use the actual, unrestricted instruction semantics. -/
import LCC.ARM.OperationProof

namespace LCC.ARM

inductive Mach.Steps (cfg : Config) (ext : ExternalCall)
    (ra : Mach.Function → Mach.Code → Ptrofs → Prop) (ge : Mach.genv) :
    Mach.State → Trace → Mach.State → Prop where
  | refl (s) : Steps cfg ext ra ge s [] s
  | cons {s m t x y} (h : Mach.Step cfg ext ra ge s x m) (rest : Steps cfg ext ra ge m y t) :
      Steps cfg ext ra ge s (x ++ y) t

namespace Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef}
  {s : List Mach.Stackframe} {ms : Mach.regset} {rs : Regset}
  {fb : Block} {c : Mach.Code} {m : Mem} {sp v : Val}
  {op : Operation} {args : List Mreg} {dst : Mreg} {ext : ExternalCall}

theorem CoreOp.destroyed (ok : CoreOp op args) : destroyed_by_op cfg op = [] := by
  cases ok <;> rfl

theorem CoreOp.parent {p : Bool} (ok : CoreOp op args)
    (h : it1_is_parent p (.Mop op args dst)) : p = true ∧ Mreg.R12 ≠ dst := by
  cases ok <;> simp [it1_is_parent] at h
  exact ⟨h.1, Ne.symm h.2⟩

theorem exec_Mop (env : EnvMatch cfg ge te) (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mop op args dst :: c) ms m) ⟨rs,m⟩)
    (ok : CoreOp op args)
    (ev : eval_operation cfg ge.symbols sp op (Mach.reglist ms args) (Mem.valid_pointer m) = some v) :
    ∃ out, Silent cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧ Match cfg ge te
      (.State s fb sp c (Mach.Regmap.set dst v (Mach.undef_regs (destroyed_by_op cfg op) ms)) m)
      ⟨out,m⟩ := by
  cases hm with
  | state stack find tr body pc ag parent =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    rw [← env.symbols] at ev
    obtain ⟨out, run, res, keep⟩ := ok.correct ag gen ev
    obtain ⟨steps, pc'⟩ := run.steps pc ext
    have other : ∀ r, r ≠ dst → out (preg_of r) = rs (preg_of r) :=
      fun r h => keep _ (fun e => h (preg_of_injective e)) (preg_of_data r).2.2.1
        (by cases r <;> rfl)
    rw [ok.destroyed]
    refine ⟨out, steps, .state stack find tr hk pc' ⟨?_, ?_⟩ ?_⟩
    · exact (keep (IR SP) (Ne.symm (preg_of_data dst).2.1) (by decide) rfl).trans ag.stack
    · intro r
      by_cases hr : r = dst
      · subst r; simpa only [Mach.Regmap.set, ↓reduceIte] using res
      · rw [other r hr]
        simpa only [Mach.Regmap.set, hr, ↓reduceIte, Mach.undef_regs] using ag.data r
    · intro h
      obtain ⟨hp, ne⟩ := ok.parent h
      exact (other .R12 ne).trans (parent hp)

theorem exec_Mlabel {l : Pos} (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mlabel l :: c) ms m) ⟨rs,m⟩) :
    ∃ out, Silent cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp c ms m) ⟨out,m⟩ := by
  cases hm with
  | state stack find tr body pc ag _ =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    change Res.ok (Plabel l :: k) = _ at gen
    cases gen
    have e : exec_data cfg te.symbols (Mem.valid_pointer m) (Plabel l) rs = some (nextinstr rs) := rfl
    refine ⟨_, .cons (pc.step_data e ext) (.refl _),
      .state stack find tr hk (pc.next rfl) ⟨ag.stack, ?_⟩ (by intro h; contradiction)⟩
    intro r
    rw [nextinstr, set_other _ _ _ _ (preg_of_data r).1]
    exact ag.data r

def CoreInstr : Mach.Instruction → Prop
  | .Mop op args _ => CoreOp op args
  | .Mlabel _ | .Mcall .. | .Mtailcall .. | .Mreturn => True
  | _ => False

/-- A static restriction on definitions, with no reference to execution,
    the translation result or the target environment. -/
def CoreProgram (ge : Mach.genv) : Prop :=
  ∀ b fd, ge.find_funct_ptr b = some fd → match fd with
  | .Internal f => ∀ i ∈ f.fn_code, CoreInstr i
  | .External _ => False

theorem CoreProgram.head {i : Mach.Instruction} (ok : CoreProgram ge)
    (wf : Mach.WfState ge (.State s fb sp (i :: c) ms m)) : CoreInstr i := by
  cases wf with
  | wf_normal_state _ _ _ _ _ _ f _ find tail =>
    exact ok _ _ find i (tail.subset (List.mem_cons_self ..))

def state_mem : Mach.State → Mem
  | .State _ _ _ _ _ m | .Callstate _ _ _ m | .Returnstate _ _ m => m

theorem Match.mem {st t} (h : Match cfg ge te st t) : t.m = state_mem st := by
  cases h <;> rfl

theorem core_step {st st' : Mach.State} {t : Asm.State} {tr : Trace}
    (env : EnvMatch cfg ge te) (ok : CoreProgram ge)
    (h : Mach.Step cfg ext (return_address_offset cfg) ge st tr st')
    (wf : Mach.WfState ge st) (hm : Match cfg ge te st t) :
    tr = [] ∧ ∃ t', Asm.Silent cfg te ext t t' ∧ Match cfg ge te st' t' := by
  obtain ⟨rs, tm⟩ := t
  have eq := hm.mem
  change tm = _ at eq
  subst tm
  cases h
  case exec_function_external hfun _ _ _ => exact False.elim (ok _ _ hfun)
  case exec_function_internal hfun alloc link saved hrs =>
    subst_vars
    obtain ⟨out, steps, mt⟩ := exec_function_internal env ext hm hfun alloc link saved
    exact ⟨rfl, _, steps, mt⟩
  case exec_return =>
    exact ⟨rfl, _, .refl _, exec_return env hm⟩
  case exec_Mreturn hfun link saved free =>
    obtain ⟨out, steps, mt⟩ := exec_Mreturn ext hm hfun link saved free
    exact ⟨rfl, _, steps, mt⟩
  case exec_Mcall addr find ret =>
    obtain ⟨out, steps, mt⟩ := exec_Mcall env ext hm find addr ret
    exact ⟨rfl, _, steps, mt⟩
  case exec_Mtailcall addr find link saved free =>
    obtain ⟨out, steps, mt⟩ := exec_Mtailcall env ext hm find addr link saved free
    exact ⟨rfl, _, steps, mt⟩
  case exec_Mlabel =>
    obtain ⟨out, steps, mt⟩ := exec_Mlabel ext hm
    exact ⟨rfl, _, steps, mt⟩
  case exec_Mop ev hrs =>
    subst_vars
    obtain ⟨out, steps, mt⟩ := exec_Mop env ext hm (ok.head wf) ev
    exact ⟨rfl, _, steps, mt⟩
  all_goals exact False.elim (ok.head wf)

theorem core_steps {st st' : Mach.State} {t : Asm.State} {tr : Trace}
    (env : EnvMatch cfg ge te) (ok : CoreProgram ge)
    (h : Mach.Steps cfg ext (return_address_offset cfg) ge st tr st')
    (wf : Mach.WfState ge st) (hm : Match cfg ge te st t) :
    tr = [] ∧ ∃ t', Asm.Silent cfg te ext t t' ∧ Match cfg ge te st' t' := by
  induction h generalizing t with
  | refl => exact ⟨rfl, _, .refl _, hm⟩
  | cons step _ ih =>
    obtain ⟨rfl, mid, run, mm⟩ := core_step env ok step wf hm
    obtain ⟨rfl, endstate, rest, mt⟩ := ih (Mach.wf_step _ _ _ _ step wf) mm
    exact ⟨rfl, endstate, run.trans rest, mt⟩

/-- Every terminating Mach execution of a successfully translated core
    program has a corresponding assembly execution with identical exit code. -/
theorem core_termination_preserved {p : Mach.Program} {tp : Asm.Program}
    {st st' : Mach.State} {tr : Trace} {n : Int32}
    (compiled : transf_program cfg p = .ok tp) (ok : CoreProgram (Genv.globalenv p))
    (init : Mach.InitialState cfg p st)
    (run : Mach.Steps cfg ext (return_address_offset cfg) (Genv.globalenv p) st tr st')
    (final : Mach.FinalState cfg st' n) :
    tr = [] ∧ ∃ t t', Asm.initial_state cfg tp = some t ∧
      Asm.Silent cfg (Genv.globalenv tp) ext t t' ∧ Asm.final_state t' = some n := by
  obtain ⟨t, ht, hm⟩ := match_initial_states compiled init
  obtain ⟨silent, t', steps, mt⟩ := core_steps (globalenv_preserved compiled) ok run
    (Mach.wf_initial _ _ init) hm
  exact ⟨silent, t, t', ht, steps, match_final_states mt final⟩

end Asmgen
end LCC.ARM
