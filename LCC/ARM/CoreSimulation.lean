/- Finite execution preservation for a syntactically specified sublanguage
   of ARM Mach. Both sides use the actual, unrestricted instruction semantics. -/
import LCC.ARM.AccessProof
import LCC.ARM.ExtendedState
import LCC.ARM.OperationSimulation

namespace LCC.ARM

inductive Mach.Steps [Mach.Host] (cfg : Config) (ext : ExternalCall)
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

theorem exec_Mlabel {l : Pos} (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mlabel l :: c) ms m) ⟨rs,m⟩) :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp c ms m) ⟨out,m⟩ := by
  cases hm with
  | state stack find tr body pc ag _ =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    change Res.ok (Plabel l :: k) = _ at gen
    cases gen
    have e : exec_data cfg te.symbols (Mem.valid_pointer m) (Plabel l) rs = some (nextinstr rs) := rfl
    refine ⟨_, .cons (pc.calm m rfl) (pc.step_data e ext) (.refl _),
      .state stack find tr hk (pc.next rfl) ⟨ag.stack, ?_⟩ (by intro h; contradiction)⟩
    intro r
    rw [nextinstr, set_other _ _ _ _ (preg_of_data r).1]
    exact ag.data r

def CoreInstr : Mach.Instruction → Prop
  | .Mbuiltin .. => False
  | _ => True

/-- A static restriction on definitions, with no reference to execution,
    the translation result or the target environment. -/
def CoreProgram (ge : Mach.genv) : Prop :=
  ∀ b fd, ge.find_funct_ptr b = some fd → match fd with
  | .Internal f => ∀ i ∈ f.fn_code, CoreInstr i
  | .External _ => False

theorem CoreProgram.of_defs {p : Mach.Program}
    (static : ∀ d ∈ p.prog_defs, match d.2 with
      | .Gvar _ => True
      | .Gfun (.Internal f) => ∀ i ∈ f.fn_code, CoreInstr i
      | .Gfun (.External _) => False) :
    CoreProgram (Genv.globalenv p) := by
  have aux (l : List MDef) (sub : l ⊆ p.prog_defs) (env : Mach.genv)
      (ok : CoreProgram env) : CoreProgram (l.foldl Genv.add_global env) := by
    induction l generalizing env with
    | nil => exact ok
    | cons d l ih =>
      apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      intro b fd find
      simp only [Genv.find_funct_ptr, Genv.add_global, PTree.gsspec] at find
      by_cases eq : b = env.next
      · rw [if_pos eq] at find
        have head := static d (sub (List.mem_cons_self ..))
        cases he : d.2 with
        | Gvar => rw [he] at find; contradiction
        | Gfun f => rw [he] at find head; cases find; cases fd <;> exact head
      · rw [if_neg eq] at find
        exact ok b fd find
  apply aux _ (List.Subset.refl _)
  intro b fd find
  simp [Genv.find_funct_ptr, Genv.empty] at find

theorem CoreProgram.head {i : Mach.Instruction} (ok : CoreProgram ge)
    (wf : Mach.WfState ge (.State s fb sp (i :: c) ms m)) : CoreInstr i := by
  cases wf with
  | wf_normal_state _ _ _ _ _ _ f _ find tail =>
    exact ok _ _ find i (tail.subset (List.mem_cons_self ..))

/-- A source step can proceed without invoking either external-call rule. -/
def Internal (ge : Mach.genv) : Mach.State → Prop
  | .State _ _ _ (.Mbuiltin .. :: _) _ _ => False
  | .Callstate _ b _ _ => ∀ ef, ge.find_funct_ptr b ≠ some (.External ef)
  | _ => True

theorem CoreProgram.internal {st : Mach.State} (ok : CoreProgram ge)
    (wf : Mach.WfState ge st) : Internal ge st := by
  cases st with
  | State _ _ _ code _ _ =>
    cases code with
    | nil => trivial
    | cons i _ => cases i <;> first | trivial | exact ok.head wf
  | Callstate _ b _ _ =>
    intro ef h
    exact ok _ _ h
  | Returnstate => trivial

def measure : Mach.State → Nat
  | .Returnstate .. => 1
  | _ => 0

theorem internal_progress {st st' : Mach.State} {t : Asm.State} {tr : Trace}
    (env : EnvMatch cfg ge te) (ok : Internal ge st)
    (h : Mach.Step cfg ext (return_address_offset cfg) ge st tr st')
    (hmatch : ExtMatch cfg ge te st t) :
    tr = [] ∧ ((∃ t', Asm.Progress cfg te ext t t' ∧ ExtMatch cfg ge te st' t') ∨
      (measure st' < measure st ∧ ExtMatch cfg ge te st' t)) := by
  obtain ⟨rs, tm⟩ := t
  obtain ⟨mem,live,hm⟩ := hmatch
  have next := live.step h
  cases h <;> simp only [state_mem,with_mem,Live] at mem live hm
  case exec_function_external hfun _ _ _ => exact False.elim (ok _ hfun)
  case exec_function_internal hfun alloc link saved hrs =>
    subst_vars
    obtain ⟨_,ta,mem₁⟩ := mem.alloc alloc
    obtain ⟨_,tl,mem₂⟩ := mem₁.store_stack link (.inr rfl)
    obtain ⟨_,ts,mem'⟩ := mem₂.store_stack saved (.inr rfl)
    obtain ⟨out, steps, mt⟩ := exec_function_internal env ext hm hfun ta tl ts
    exact ⟨rfl, .inl ⟨_, steps, mem', next, mt⟩⟩
  case exec_return =>
    exact ⟨rfl, .inr ⟨by simp [measure], mem, next, exec_return env hm⟩⟩
  case exec_Mreturn hfun link saved free =>
    obtain ⟨ps,ra⟩ := LiveStack.links live.2
    obtain ⟨_,tf,mem'⟩ := mem.free free
    obtain ⟨out, steps, mt⟩ := exec_Mreturn ext hm hfun
      (mem.load_frame link ps) (mem.load_frame saved ra) tf
    exact ⟨rfl, .inl ⟨_, steps, mem', next, mt⟩⟩
  case exec_Mcall addr find ret =>
    obtain ⟨out, steps, mt⟩ := exec_Mcall env ext hm find addr ret
    exact ⟨rfl, .inl ⟨_, steps, mem, next, mt⟩⟩
  case exec_Mtailcall addr find link saved free =>
    obtain ⟨ps,ra⟩ := LiveStack.links live.2
    obtain ⟨_,tf,mem'⟩ := mem.free free
    obtain ⟨out, steps, mt⟩ := exec_Mtailcall env ext hm find addr
      (mem.load_frame link ps) (mem.load_frame saved ra) tf
    exact ⟨rfl, .inl ⟨_, steps, mem', next, mt⟩⟩
  case exec_Mlabel =>
    obtain ⟨out, steps, mt⟩ := exec_Mlabel ext hm
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt⟩⟩
  case exec_Mop ev hrs =>
    subst_vars
    rw [mem.valid] at ev
    obtain ⟨out, steps, mt⟩ := exec_Mop env ext hm ev
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt⟩⟩
  case exec_Mcond_true ev find lookup hrs =>
    subst_vars
    rw [mem.valid] at ev
    obtain ⟨out, steps, mt⟩ := exec_Mcond_true ext hm ev find lookup
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt⟩⟩
  case exec_Mcond_false ev hrs =>
    subst_vars
    rw [mem.valid] at ev
    obtain ⟨out, steps, mt⟩ := exec_Mcond_false ext hm ev
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt⟩⟩
  case exec_Mgoto find lookup =>
    obtain ⟨out, steps, mt⟩ := exec_Mgoto ext hm find lookup
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt⟩⟩
  case exec_Mjumptable arg idx find lookup hrs =>
    subst_vars
    obtain ⟨out, steps, mt⟩ := exec_Mjumptable ext hm arg idx find lookup
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt⟩⟩
  case exec_Mgetstack ld =>
    obtain ⟨_,tl,less⟩ := mem.load_stack ld
    obtain ⟨out, steps, mt⟩ := exec_Mgetstack ext hm tl
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt.lower less⟩⟩
  case exec_Mgetparam find link ld hrs =>
    subst_vars
    obtain ⟨_,tl,less⟩ := mem.load_stack ld
    obtain ⟨out, steps, mt⟩ := exec_Mgetparam ext hm find
      (mem.load_frame link (LiveStack.links live.2).1) tl
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt.lower less⟩⟩
  case exec_Mload ev ld hrs =>
    subst_vars
    obtain ⟨_,tl,less⟩ := mem.load ld
    obtain ⟨out, steps, mt⟩ := exec_Mload ext hm ev tl
    exact ⟨rfl, .inl ⟨_, steps.progress, mem, next, mt.lower less⟩⟩
  case exec_Mstore ev save hrs =>
    subst_vars
    obtain ⟨_,ts,mem'⟩ := mem.store save (hm.agree.data _)
    obtain ⟨out, steps, mt⟩ := exec_Mstore ext hm ev ts
    exact ⟨rfl, .inl ⟨_, steps.progress, mem', next, mt⟩⟩
  case exec_Msetstack save hrs =>
    subst_vars
    obtain ⟨_,ts,mem'⟩ := mem.store_stack save (hm.agree.data _)
    obtain ⟨out, steps, mt⟩ := exec_Msetstack ext hm ts
    exact ⟨rfl, .inl ⟨_, steps.progress, mem', next, mt⟩⟩
  all_goals exact False.elim ok


theorem memory_step {st st' : Mach.State} {t : Asm.State} {tr : Trace}
    (env : EnvMatch cfg ge te) (ok : Internal ge st)
    (h : Mach.Step cfg ext (return_address_offset cfg) ge st tr st')
    (hmatch : ExtMatch cfg ge te st t) :
    tr = [] ∧ ∃ t', Asm.Silent cfg te ext t t' ∧ ExtMatch cfg ge te st' t' := by
  obtain ⟨rfl,progress⟩ := internal_progress env ok h hmatch
  rcases progress with ⟨out,steps,mt⟩ | ⟨_,mt⟩
  · exact ⟨rfl,out,steps.silent,mt⟩
  · exact ⟨rfl,t,.refl _,mt⟩

theorem core_steps {st st' : Mach.State} {t : Asm.State} {tr : Trace}
    (env : EnvMatch cfg ge te) (ok : CoreProgram ge)
    (h : Mach.Steps cfg ext (return_address_offset cfg) ge st tr st')
    (wf : Mach.WfState ge st) (hm : ExtMatch cfg ge te st t) :
    tr = [] ∧ ∃ t', Asm.Silent cfg te ext t t' ∧ ExtMatch cfg ge te st' t' := by
  induction h generalizing t with
  | refl => exact ⟨rfl, _, .refl _, hm⟩
  | cons step _ ih =>
    obtain ⟨rfl, mid, run, mm⟩ := memory_step env (ok.internal wf) step hm
    obtain ⟨rfl, endstate, rest, mt⟩ := ih (Mach.wf_step _ _ _ _ step wf) mm
    exact ⟨rfl, endstate, run.trans rest, mt⟩

/-- Every terminating Mach execution of a successfully translated internal
    program with no builtins has a corresponding assembly execution with
    identical exit code. Explicit stores may consume undefined values. -/
theorem core_termination_preserved {p : Mach.Program} {tp : Asm.Program}
    {st st' : Mach.State} {tr : Trace} {n : Int32}
    (compiled : transf_program cfg p = .ok tp) (ok : CoreProgram (Genv.globalenv p))
    (init : Mach.InitialState cfg p st)
    (run : Mach.Steps cfg ext (return_address_offset cfg) (Genv.globalenv p) st tr st')
    (final : Mach.FinalState cfg st' n) :
    tr = [] ∧ ∃ t t', Asm.initial_state cfg tp = some t ∧
      Asm.Silent cfg (Genv.globalenv tp) ext t t' ∧ Asm.final_state t' = some n := by
  obtain ⟨t, ht, hm⟩ := ext_initial compiled init
  obtain ⟨silent, t', steps, mt⟩ := core_steps (globalenv_preserved compiled) ok run
    (Mach.wf_initial _ _ init) hm
  exact ⟨silent, t, t', ht, steps, ext_final mt final⟩

end Asmgen
end LCC.ARM
