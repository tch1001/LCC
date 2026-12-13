/-
  Forward and backward simulation for straight-line integer entry functions.
  Membership is syntactic. The proof assumes no termination, successful
  source execution, memory initialization, or evaluation certificate.
-/
import LCC.AArch64.AsmFrames
import LCC.AArch64.AsmStraight

namespace LCC.AArch64

theorem Mach.semantics_receptive [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (p : Mach.program) :
    Smallstep.Receptive (Mach.semantics abi ret p) := by
  constructor
  · intro s t₁ s₁ t₂ hs hm
    have silent (he : t₁ = E0) : ∃ s₂, (Mach.semantics abi ret p).Step s t₂ s₂ := by
      subst t₁
      cases hm
      exact ⟨_, hs⟩
    cases hs with
    | exec_Mbuiltin s f sp rs m ef args res c vargs t vres rs' m' hargs hext hrs =>
      obtain ⟨v, m₂, h⟩ := (external_call_spec ef).ec_receptive _ _ _ _ _ _ _ hext hm
      exact ⟨_, Mach.Step.exec_Mbuiltin _ _ _ _ _ _ _ _ _ _ _ v _ m₂ hargs h rfl⟩
    | exec_function_external s fb rs m t rs' ef args vres m' hfun hargs hext hrs =>
      obtain ⟨v, m₂, h⟩ := (external_call_spec ef).ec_receptive _ _ _ _ _ _ _ hext hm
      exact ⟨_, Mach.Step.exec_function_external _ _ _ _ _ _ _ _ v m₂ hfun hargs h rfl⟩
    | _ => exact silent rfl
  · intro s t s' hs
    cases hs with
    | exec_Mbuiltin _ _ _ _ _ ef _ _ _ _ _ _ _ _ _ hext _ =>
      exact (external_call_spec ef).ec_trace_length _ _ _ _ _ _ hext
    | exec_function_external _ _ _ _ _ _ ef _ _ _ _ _ hext _ =>
      exact (external_call_spec ef).ec_trace_length _ _ _ _ _ _ hext
    | _ => exact Nat.zero_le _

namespace Asmgen
open Asm Smallstep

inductive IntegerOp : Operation → List Mreg → Prop where
  | int (x : Int32) : IntegerOp (.Ointconst x) []
  | long (x : Int64) : IntegerOp (.Olongconst x) []
  | bin (b : BinaryInt) (a1 a2 : Mreg) : IntegerOp b.op [a1, a2]

/-- This predicate only inspects instruction syntax. -/
inductive IntegerCode : Mach.code → Prop where
  | ret : IntegerCode [.Mreturn]
  | op {op args dst c} (ok : IntegerOp op args) (tail : IntegerCode c) :
      IntegerCode (.Mop op args dst :: c)

theorem IntegerOp.simulate [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {sg : Mach.genv} {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset}
    {op : Operation} {args : List Mreg} {dst : Mreg} {m : Mem} {sp x : Val}
    {reloc : Ident → Bool} {ac k : Code}
    (ok : IntegerOp op args)
    (eval : eval_operation sg sp op (Mach.reglist ms args) m = some x)
    (tr : transl_op reloc op args dst k = .ok ac)
    (loc : Located ge rs ac) (agree : Agree ms rs) :
    ∃ t, Plus (Step abi rel) ge (.State rs m) E0 (.State t m) ∧
      Located ge t k ∧ t .SP = rs .SP ∧
      Agree (Mach.Regmap.set dst x (Mach.undef_regs (destroyed_by_op op) ms)) t := by
  cases ok with
  | int n =>
    change some (.Vint n) = some x at eval
    cases eval
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm32 rd n k)) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    obtain ⟨t, run, next, eff⟩ := loadimm32_steps abi rel m loc
    exact ⟨t, run, next, eff.preserved _ (by decide) (by simp),
      agree.set (ireg_of_eq hd) eff (.lessdef_refl _)⟩
  | long n =>
    change some (.Vlong n) = some x at eval
    cases eval
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm64 rd n k)) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    obtain ⟨t, run, next, eff⟩ := loadimm64_steps abi rel m loc
    exact ⟨t, run, next, eff.preserved _ (by decide) (by simp),
      agree.set (ireg_of_eq hd) eff (.lessdef_refl _)⟩
  | bin b a1 a2 =>
    have hx : b.eval (ms a1) (ms a2) = x :=
      Option.some.inj ((b.eval_eq sg sp (ms a1) (ms a2) m).symm.trans eval)
    subst x
    obtain ⟨t, run, next, tsp, agree'⟩ := b.steps abi rel m tr loc agree
    rw [b.destroyed]
    exact ⟨t, plus_one _ run, next, tsp, agree'⟩

/-- The entry point, a translated suffix, or the final return to null. -/
inductive IntegerMatch (syms : Symbols) (ge : Asm.Genv) (fb : Block) (f : Mach.Function) :
    Mach.State → State → Prop where
  | entry {rs : Regset} {m : Mem} (pc : rs .PC = .Vptr fb POfs.zero)
      (sp : rs .SP = Vnullptr) (ra : rs (.IR .X30) = Vnullptr) :
      IntegerMatch syms ge fb f (.Callstate [] fb (Mach.Regmap.init .Vundef) m) (.State rs m)
  | run {ms : Mach.regset} {rs : Regset} {m : Mem} {b : Block} {ofs : Ptrofs}
      {c : Mach.code} {p : Bool} {ac : Code} (good : IntegerCode c)
      (tr : transl_code syms f c p = .ok ac) (loc : Located ge rs ac)
      (sp : rs .SP = .Vptr b ofs) (agree : Agree ms rs) :
      IntegerMatch syms ge fb f (.State [] fb (.Vptr b ofs) c ms m) (.State rs m)
  | done {ms : Mach.regset} {rs : Regset} {m : Mem} (pc : rs .PC = Vnullptr)
      (agree : Agree ms rs) :
      IntegerMatch syms ge fb f (.Returnstate [] ms m) (.State rs m)

theorem IntegerMatch.final {syms : Symbols} {ge : Asm.Genv} {fb : Block} {f : Mach.Function}
    {s : Mach.State} {t : State} {n : Int32} (matchst : IntegerMatch syms ge fb f s t)
    (final : Mach.FinalState s n) : FinalState t n := by
  cases matchst <;> cases final
  case done.final_state_intro =>
    rename_i ms rs m pc agree r loc result
    change Rpair.One Mreg.R0 = .One r at loc
    cases loc
    have h := agree .R0
    rw [result] at h
    exact .final_state_intro _ _ _ pc ((show ∀ {v : Val}, Val.lessdef (.Vint n) v → v = .Vint n
      from fun {_} hv => by cases hv; rfl) h)

theorem IntegerMatch.step [ExternalCalls] {abi : Archi.AbiKind} (rel : Relocation)
    {ret : Mach.Function → Mach.code → Ptrofs → Prop}
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    {fb : Block} {f : Mach.Function} (trprog : match_prog syms p tp)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
    (body : IntegerCode f.fn_code)
    {s s' : Mach.State} {trace : Trace} {t : State}
    (step : Mach.Step abi ret (LCC.Genv.globalenv p) s trace s')
    (matchst : IntegerMatch syms (LCC.Genv.globalenv tp) fb f s t) :
    ∃ t', Plus (Step abi rel) (LCC.Genv.globalenv tp) t trace t' ∧
      IntegerMatch syms (LCC.Genv.globalenv tp) fb f s' t' := by
  cases matchst with
  | entry pc sp ra =>
    cases step with
    | exec_function_internal _ _ _ _ f' m₁ m₂ m₃ b ms' hfun alloc saveSP saveRA hrs =>
      have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
      subst f'
      obtain ⟨ac, htr, loc⟩ := function_entry trprog fn pc
      have hs : Mach.parent_sp [] = Vnullptr := rfl
      have hr : Mach.parent_ra [] = Vnullptr := rfl
      rw [hs, ← sp] at saveSP
      rw [hr, ← ra] at saveRA
      obtain ⟨t, run, loc', tsp, _, _⟩ := prologue_steps abi rel loc alloc saveSP saveRA
      refine ⟨_, run, .run body htr loc' tsp ?_⟩
      intro r
      rw [hrs]
      simp only [destroyed_at_function_entry, Mach.undef_regs, Mach.Regmap.set,
        Mach.Regmap.init, ite_self]
      exact .lessdef_undef _
    | exec_function_external _ _ _ _ _ _ _ _ _ _ hfun =>
      cases Option.some.inj (hfun.symm.trans fn)
  | run good tr loc sp agree =>
    cases good with
    | ret =>
      cases step with
      | exec_Mreturn _ _ _ _ _ _ _ f' m' hfun loadSP loadRA free =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        change Res.ok (make_epilogue f [.Pret .X30]) = .ok _ at tr
        cases tr
        obtain ⟨t, leave, pc, _, preserved⟩ := epilogue_steps abi rel loc sp loadSP loadRA free
        exact ⟨_, leave, .done pc (fun r => by rw [preserved]; exact agree r)⟩
    | op ok tail =>
      cases step with
      | exec_Mop _ _ _ _ _ _ _ _ _ v ms' eval hrs =>
        obtain ⟨k, hk, hop⟩ := transl_op_inv tr
        obtain ⟨t, run, next, tsp, agree'⟩ := ok.simulate abi rel eval hop loc agree
        subst ms'
        exact ⟨_, run, .run tail hk next (tsp.trans sp) agree'⟩
  | done => cases step

theorem integer_forward [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {fb : Block} {f : Mach.Function}
    (tr : transf_program syms p = .ok tp)
    (main : LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some fb)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
    (body : IntegerCode f.fn_code) :
    ForwardSimulation (Mach.semantics abi ret p) (Asm.semantics abi rel tp) := by
  have h := transf_program_match tr
  apply forward_simulation_plus (senv_preserved h).2.1
    (IntegerMatch syms (LCC.Genv.globalenv tp) fb f)
  · intro s init
    cases init with
    | initial_state_intro b m hm hb =>
      have he : b = fb := Option.some.inj (hb.symm.trans main)
      subst b
      obtain ⟨rs, start, pc, sp, ra⟩ := match_initial h hm main
      exact ⟨_, start, .entry pc sp ra⟩
  · exact fun _ _ _ hm hf => hm.final hf
  · exact fun _ _ _ hs _ hm => IntegerMatch.step rel h fn body hs hm

theorem integer_backward [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {fb : Block} {f : Mach.Function}
    (tr : transf_program syms p = .ok tp)
    (main : LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some fb)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
    (body : IntegerCode f.fn_code) :
    BackwardSimulation (Mach.semantics abi ret p) (Asm.semantics abi rel tp) :=
  forward_to_backward_simulation _ _ (integer_forward abi ret rel tr main fn body)
    (Mach.semantics_receptive abi ret p) (semantics_determinate abi rel tp)

end Asmgen
end LCC.AArch64
