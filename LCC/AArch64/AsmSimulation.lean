/-
  Forward and backward simulation for Mach programs with control flow and calls.
  Membership is syntactic. The proof assumes no termination, successful
  source execution, memory initialization, or evaluation certificate.
-/
import LCC.AArch64.AsmBuiltin
import LCC.AArch64.AsmCoverage

namespace LCC.AArch64

theorem Mach.semantics_receptive [ExternalCalls] [Mach.Origin] (abi : Archi.AbiKind)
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

private theorem choice_steps [ExternalCalls] (abi : Archi.AbiKind)
    {rel : Relocation} {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset} {tm : Mem}
    {dst : Mreg} {v x : Val} {ac k : Code}
    (plan : ChoicePlan rel ge tm (preg_of dst) v k ac rs) (le : Val.lessdef x v)
    (loc : Located ge rs ac) (agree : Agree ms rs) :
    ∃ t, Plus (Step abi rel) ge (.State rs tm) E0 (.State t tm) ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧
      (∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r)) ∧ Agree (Mach.Regmap.set dst x ms) t := by
  obtain ⟨t, run, next, tsp, same, result, kept⟩ := plan.steps abi loc
  refine ⟨t, run, next, tsp, same, kept, ?_⟩
  intro r
  by_cases e : r = dst
  · subst r
    simpa [Mach.Regmap.set] using Val.lessdef_trans _ _ _ le result
  · rw [kept r e]
    simpa [Mach.Regmap.set, e] using agree r

theorem SupportedOp.simulate [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation) (tm : Mem)
    {sg : Mach.genv} {ge : Asm.Genv} {ms : Mach.regset} {rs : Regset}
    {op : Operation} {args : List Mreg} {dst : Mreg} {m : Mem} {b : Block} {p : Ptrofs} {x : Val}
    {reloc : Ident → Bool} {ac k : Code}
    (ok : SupportedOp op args)
    (sym : ∀ id, LCC.Genv.find_symbol ge id = LCC.Genv.find_symbol sg id)
    (sp : rs .SP = .Vptr b p) (ext : Mem.«extends» m tm)
    (eval : eval_operation sg (.Vptr b p) op (Mach.reglist ms args) m = some x)
    (tr : transl_op reloc op args dst k = .ok ac)
    (loc : Located ge rs ac) (agree : Agree ms rs) :
    ∃ t, Plus (Step abi rel) ge (.State rs tm) E0 (.State t tm) ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧
      (∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r)) ∧
      Agree (Mach.Regmap.set dst x (Mach.undef_regs (destroyed_by_op op) ms)) t := by
  cases ok with
  | cmp c args =>
    change some (Val.of_optbool (eval_condition c (Mach.reglist ms args) m)) = some x at eval
    cases eval
    exact choice_steps abi (cmp_plan rel ge tm rs tr)
      (Val.of_optbool_lessdef _ _ (fun _ h => condition_refine c agree ext h)) loc agree
  | sel c ty a b args =>
    change some (Val.select (eval_condition c (Mach.reglist ms args) m) (ms a) (ms b) ty) = some x at eval
    cases eval
    exact choice_steps abi (select_plan rel ge tm rs tr) (select_refine agree ext) loc agree
  | rounded sz n a =>
    have value := rounded_eval sz n agree eval
    obtain ⟨t, run, next, tsp, same, result, kept⟩ :=
      (rounded_plan sz n rel ge rs tr).steps abi tm loc
    refine ⟨t, run, next, tsp, same, kept, ?_⟩
    intro r
    by_cases e : r = dst
    · subst r
      rw [result, ← value]
      simp only [Mach.Regmap.set, if_true]
      exact .lessdef_refl _
    · rw [kept r e]
      simpa [Mach.Regmap.set, e] using (agree.undef (destroyed_by_op (rounded_op sz n))) r
  | reg ok =>
    have le := ok.lessdef sym agree sp eval
    obtain ⟨t, run, next, tsp, same, result, kept⟩ :=
      (ok.plan rel ge rs sp tr).steps abi tm loc
    rw [ok.destroyed]
    refine ⟨t, run, next, tsp, same, kept, ?_⟩
    intro r
    by_cases e : r = dst
    · subst r
      rw [result]
      simpa [Mach.Regmap.set] using le
    · rw [kept r e]
      simpa [Mach.Regmap.set, Mach.undef_regs, e] using agree r
  | int n =>
    change some (.Vint n) = some x at eval
    cases eval
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm32 rd n k)) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    obtain ⟨t, run, next, same, eff⟩ := loadimm32_steps abi rel tm loc
    exact ⟨t, run, next, eff.preserved _ (by decide) (by simp), same,
      effect_keeps (ireg_of_eq hd) eff, agree.set (ireg_of_eq hd) eff (.lessdef_refl _)⟩
  | long n =>
    change some (.Vlong n) = some x at eval
    cases eval
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm64 rd n k)) = .ok ac at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    obtain ⟨t, run, next, same, eff⟩ := loadimm64_steps abi rel tm loc
    exact ⟨t, run, next, eff.preserved _ (by decide) (by simp), same,
      effect_keeps (ireg_of_eq hd) eff, agree.set (ireg_of_eq hd) eff (.lessdef_refl _)⟩
  | bin b a1 a2 =>
    have hx : b.eval (ms a1) (ms a2) = x :=
      Option.some.inj ((b.eval_eq sg (.Vptr _ _) (ms a1) (ms a2) m).symm.trans eval)
    subst x
    obtain ⟨t, run, next, tsp, same, kept, agree'⟩ := b.steps abi rel tm tr loc agree
    rw [b.destroyed]
    exact ⟨t, plus_one _ run, next, tsp, same, kept, agree'⟩

/-- A suspended caller records a specific translated suffix and a proof that
    the saved return address points at it. -/
inductive StackMatch (calls : Bool) (syms : Symbols) (p : Mach.program) (tp : Asm.Program) :
    List Mach.Stackframe → Prop where
  | nil : StackMatch calls syms p tp []
  | push {stack fb f b ofs ra c ac}
      (valid : StackMatch calls syms p tp stack)
      (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
      (body : SupportedCode calls f.fn_code) (good : SupportedCode calls c)
      (tr : transl_code syms f c false = .ok ac)
      (resume : ∀ t : Regset, t .PC = .Vptr fb ra → Located (LCC.Genv.globalenv tp) t ac) :
      StackMatch calls syms p tp (.Stackframe fb (.Vptr b ofs) (.Vptr fb ra) c :: stack)

theorem StackMatch.defined {calls syms p tp stack} (valid : StackMatch calls syms p tp stack) :
    Mach.parent_sp stack ≠ .Vundef ∧ Mach.parent_ra stack ≠ .Vundef := by
  cases valid <;> simp [Mach.parent_sp, Mach.parent_ra, Mach.Origin.sp, Mach.Origin.ra, Vnullptr, LCC.Archi.ptr64]

def Eligible (calls : Bool) (p : Mach.program) (fb : Block) : Prop :=
  ∀ f, LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f) →
    SupportedCode calls f.fn_code

theorem eligible_defs {p : Mach.program} (ok : ∀ id f,
    (id, .Gfun (.Internal f)) ∈ p.prog_defs → SupportedCode true f.fn_code) :
    ∀ fb, Eligible true p fb := by
  intro fb f fn
  obtain ⟨id, hin⟩ := LCC.Genv.find_funct_ptr_inversion p fn
  exact ok id f hin

inductive IntegerMatch (calls : Bool) (syms : Symbols) (p : Mach.program) (tp : Asm.Program) :
    Mach.State → State → Prop where
  | entry {stack fb ms rs m tm}
      (valid : StackMatch calls syms p tp stack) (eligible : Eligible calls p fb)
      (pc : rs Preg.PC = Val.Vptr fb POfs.zero)
      (sp : rs Preg.SP = Mach.parent_sp stack) (ra : rs (.IR .X30) = Mach.parent_ra stack)
      (agree : Agree ms rs) (ext : Mem.«extends» m tm) :
      IntegerMatch calls syms p tp (.Callstate stack fb ms m) (.State rs tm)
  | run {stack fb f} {ms : Mach.regset} {rs : Regset} {m tm : Mem} {b : Block} {ofs : Ptrofs}
      {c : Mach.code} {before : Bool} {ac : Code} (valid : StackMatch calls syms p tp stack)
      (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
      (body : SupportedCode calls f.fn_code) (good : SupportedCode calls c)
      (tr : transl_code syms f c before = .ok ac) (loc : Located (LCC.Genv.globalenv tp) rs ac)
      (sp : rs .SP = .Vptr b ofs) (pc : InBlock rs fb) (agree : Agree ms rs) (ext : Mem.«extends» m tm)
      (cached : before = true → rs (.IR .X15) = Mach.parent_sp stack) :
      IntegerMatch calls syms p tp (.State stack fb (.Vptr b ofs) c ms m) (.State rs tm)
  | done {stack} {ms : Mach.regset} {rs : Regset} {m tm : Mem}
      (valid : StackMatch calls syms p tp stack)
      (pc : rs .PC = Mach.parent_ra stack) (sp : rs .SP = Mach.parent_sp stack)
      (agree : Agree ms rs) (ext : Mem.«extends» m tm) :
      IntegerMatch calls syms p tp (.Returnstate stack ms m) (.State rs tm)

theorem IntegerMatch.final {calls syms p tp} {s : Mach.State} {t : State} {n : Int32}
    (matchst : IntegerMatch calls syms p tp s t) (final : Mach.FinalState s n) : FinalState t n := by
  cases final with
  | final_state_intro ms m r n loc result =>
    cases matchst with
    | done _ pc sp agree ext =>
      change Rpair.One Mreg.R0 = .One r at loc
      cases loc
      have h := agree .R0
      rw [result] at h
      exact .final_state_intro _ _ _ pc ((show ∀ {v : Val}, Val.lessdef (.Vint n) v → v = .Vint n
        from fun {_} hv => by cases hv; rfl) h)

/-- Mach's return from the intermediate Returnstate is silent. The
    assembly return instruction has already set PC to the caller. -/
def measure : Mach.State → Nat
  | .Returnstate .. => 1
  | _ => 0

set_option maxHeartbeats 600000 in
theorem IntegerMatch.step [ExternalCalls] {abi : Archi.AbiKind} (rel : Relocation)
    {ret : Mach.Function → Mach.code → Ptrofs → Prop}
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {calls : Bool}
    (trprog : match_prog syms p tp)
    (coverage : calls = true → ∀ fb, Eligible calls p fb)
    (returns : calls = true → ret = return_address_offset syms)
    {s s' : Mach.State} {trace : Trace} {t : State}
    (step : Mach.Step abi ret (LCC.Genv.globalenv p) s trace s')
    (matchst : IntegerMatch calls syms p tp s t) :
    (∃ t', Plus (Step abi rel) (LCC.Genv.globalenv tp) t trace t' ∧
      IntegerMatch calls syms p tp s' t') ∨
      (measure s' < measure s ∧ trace = E0 ∧ IntegerMatch calls syms p tp s' t) := by
  cases matchst with
  | @entry stack fb ms rs m tm valid eligible pc sp ra agree ext =>
    left
    cases step with
    | exec_function_internal _ _ _ _ f m₁ m₂ m₃ b ms' fn alloc saveSP saveRA hrs =>
      subst ms'
      obtain ⟨ac, htr, loc⟩ := function_entry trprog fn pc
      obtain ⟨t, tm', run, loc', tsp, parent, same, agree', ext'⟩ :=
        enter_extends abi rel loc sp ra agree ext alloc saveSP saveRA
      exact ⟨_, run, .run valid fn (eligible f fn) (eligible f fn) htr loc' tsp
        (same fb ⟨_, pc⟩) agree' ext' (fun _ => parent)⟩
    | exec_function_external _ _ _ _ _ ms' _ _ _ _ fn args call hrs =>
      subst ms'
      rw [← sp] at args
      obtain ⟨t, tm', run, pc', sp', agree', ext'⟩ :=
        external_step abi rel trprog fn pc agree ext args call
      exact ⟨_, plus_one _ run, .done valid (pc'.trans ra) (sp'.trans sp) agree' ext'⟩
  | @run stack fb f ms rs m tm b ofs c before ac valid fn body good tr loc sp pc agree ext cached =>
    left
    cases good with
    | nil => cases step
    | returning _ =>
      obtain ⟨k, _, hi⟩ := transl_cons_inv tr
      cases step with
      | exec_Mreturn _ _ _ _ _ _ _ f' m' hfun loadSP loadRA free =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        change Res.ok (make_epilogue f (.Pret .X30 :: k)) = .ok _ at hi
        cases hi
        obtain ⟨tm', free', ext'⟩ := Mem.free_parallel_extends ext free
        obtain ⟨defSP, defRA⟩ := valid.defined
        obtain ⟨t, leave, pc, tsp, preserved⟩ := epilogue_steps abi rel loc sp
          (load_defined_extends ext loadSP defSP) (load_defined_extends ext loadRA defRA) free'
        exact ⟨_, leave, .done valid pc tsp (fun r => by rw [preserved]; exact agree r) ext'⟩
    | @op op args dst c ok tail =>
      cases step with
      | exec_Mop _ _ _ _ _ _ _ _ _ v ms' eval hrs =>
        obtain ⟨k, hk, hop⟩ := transl_op_inv tr
        obtain ⟨t, run, next, tsp, same, kept, agree'⟩ :=
          ok.simulate abi rel tm (symbols_preserved trprog) sp ext eval hop loc agree
        subst ms'
        refine ⟨_, run, .run valid fn body tail hk next (tsp.trans sp) (same fb pc) agree' ext ?_⟩
        intro h
        have h' : before = true ∧ dst ≠ .R15 := by simpa [it1_is_parent] using h
        exact (kept .R15 (Ne.symm h'.2)).trans (cached h'.1)
    | @get off ty dst c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      cases step with
      | exec_Mgetstack _ _ _ _ _ _ _ _ _ v load =>
        change loadind .XSP off ty dst k = .ok ac at hi
        obtain ⟨t, run, next, tsp, same, _, agree'⟩ := loadind_steps abi rel (by decide) hi loc sp agree ext load
        exact ⟨_, run, .run valid fn body tail hk next (tsp.trans sp) (same fb pc) agree' ext (by simp [it1_is_parent])⟩
    | @put src off ty c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      cases step with
      | exec_Msetstack _ _ _ _ _ _ _ _ _ _ ms' store hrs =>
        subst ms'
        change storeind src .XSP off ty k = .ok ac at hi
        obtain ⟨t, tm', run, next, tsp, same, kept, agree', ext'⟩ :=
          storeind_steps abi rel hi loc sp agree ext store
        exact ⟨_, run, .run valid fn body tail hk next (tsp.trans sp) (same fb pc) agree' ext'
          (fun h => (kept .R15).trans (cached h))⟩
    | @param off ty dst c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      cases step with
      | exec_Mgetparam _ _ f' _ _ _ _ _ _ _ v ms' hfun link load hrs =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        subst ms'
        obtain ⟨t, run, next, tsp, same, newCache, agree'⟩ :=
          getparam_steps abi rel hi loc sp cached agree ext link load
        exact ⟨_, run, .run valid fn body tail hk next (tsp.trans sp) (same fb pc) agree' ext newCache⟩
    | @load chunk addr args dst c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      cases step with
      | exec_Mload _ _ _ _ _ _ _ _ _ _ _ _ ms' eval load hrs =>
        subst ms'
        change transl_load syms chunk addr args dst k = .ok ac at hi
        obtain ⟨t, run, next, tsp, same, agree'⟩ :=
          transl_load_steps abi rel (symbols_preserved trprog) hi loc sp agree ext eval load
        exact ⟨_, run, .run valid fn body tail hk next (tsp.trans sp) (same fb pc) agree' ext (by simp [it1_is_parent])⟩
    | @store chunk addr args src c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      cases step with
      | exec_Mstore _ _ _ _ _ _ _ _ _ _ _ _ ms' eval store hrs =>
        subst ms'
        change transl_store syms chunk addr args src k = .ok ac at hi
        obtain ⟨t, tm', run, next, tsp, same, agree', ext'⟩ :=
          transl_store_steps abi rel (symbols_preserved trprog) hi loc sp agree ext eval store
        exact ⟨_, run, .run valid fn body tail hk next (tsp.trans sp) (same fb pc) agree' ext' (by simp [it1_is_parent])⟩
    | @label lbl c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change Res.ok (.Plabel lbl :: k) = .ok ac at hi
      cases hi
      cases step
      have hs : Step abi rel (LCC.Genv.globalenv tp) (.State rs tm) E0 (.State (nextinstr rs) tm) :=
        loc.step abi (fun _ => rfl)
      exact ⟨_, plus_one _ hs, .run valid fn body tail hk (loc.next rfl) sp
        (same_block_next (rs := rs) rfl fb pc) agree.next ext (by simp [it1_is_parent])⟩
    | @jump lbl c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change Res.ok (.Pb lbl :: k) = .ok ac at hi
      cases hi
      cases step with
      | exec_Mgoto _ _ f' _ _ _ _ _ _ hfun hfind =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        obtain ⟨t, jump, tsp, tpc, agree', target, suffix, ht, next⟩ :=
          branch_step abi rel (m := tm) trprog fn body hfind loc pc rfl rfl agree (fun _ => rfl)
        exact ⟨_, plus_one _ jump, .run valid fn body target ht next (tsp.trans sp) tpc agree' ext (by simp)⟩
    | @branch cond args lbl c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change transl_cond_branch cond args lbl k = .ok ac at hi
      have plan := branch_plan rel (LCC.Genv.globalenv tp) tm rs hi
      cases step with
      | exec_Mcond_true _ _ f' _ _ _ _ _ _ _ _ ms' eval hfun hfind hrs =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        subst ms'
        rw [show condition_value rs tm cond args = some true from condition_refine cond agree ext eval] at plan
        obtain ⟨u, i, prep, ready, usp, same, kept, fire⟩ := plan.prepare abi loc
        have agree' : Agree ms u := fun r => by rw [kept]; exact agree r
        obtain ⟨t, jump, tsp, tpc, agree'', target, suffix, ht, next⟩ :=
          branch_step abi rel (m := tm) trprog fn body hfind ready (same fb pc) rfl rfl agree' fire
        exact ⟨_, star_plus_trans _ prep (plus_one _ jump) rfl,
          .run valid fn body target ht next (tsp.trans (usp.trans sp)) tpc agree'' ext (by simp)⟩
      | exec_Mcond_false _ _ _ _ _ _ _ _ _ ms' eval hrs =>
        subst ms'
        rw [show condition_value rs tm cond args = some false from condition_refine cond agree ext eval] at plan
        obtain ⟨u, i, prep, ready, usp, same, kept, fire⟩ := plan.prepare abi loc
        have agree' : Agree ms u := fun r => by rw [kept]; exact agree r
        have hs : Step abi rel (LCC.Genv.globalenv tp) (.State u tm) E0 (.State (nextinstr u) tm) :=
          ready.step abi fire
        exact ⟨_, star_plus_trans _ prep (plus_one _ hs) rfl,
          .run valid fn body tail hk (ready.next rfl) (usp.trans sp)
            (same_block_next (rs := u) rfl fb (same fb pc)) agree'.next ext (by simp [it1_is_parent])⟩
    | @table a tbl c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨r, hr, rfl⟩ := transl_table_inv hi
      cases step with
      | exec_Mjumptable _ _ f' _ _ _ _ _ _ _ _ _ ms' arg nth hfun hfind hrs =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        subst ms'
        obtain ⟨t, jump, tsp, tpc, agree', target, suffix, ht, next⟩ :=
          branch_step abi rel (temp := Asm.set rs (.IR .X16) .Vundef) (m := tm) trprog fn body hfind loc pc rfl rfl
            (agree.scratch.undef destroyed_by_jumptable) (table_instr hr arg nth agree rel _ tm)
        exact ⟨_, plus_one _ jump, .run valid fn body target ht next (tsp.trans sp) tpc agree' ext (by simp)⟩
    | @builtin ef args res c tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      change Res.ok (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k) =
        .ok ac at hi
      cases hi
      cases step with
      | exec_Mbuiltin _ _ _ _ _ _ _ _ _ _ _ _ ms' _ args call he =>
        subst ms'
        rw [← sp] at args
        obtain ⟨t, tm', run, next, tsp, same, agree', ext'⟩ :=
          builtin_step abi rel trprog loc agree ext args call
        exact ⟨_, plus_one _ run, .run valid fn body tail hk next (tsp.trans sp) (same fb pc) agree' ext' (by simp [it1_is_parent])⟩
    | tailcall enabled _ =>
      obtain ⟨k, _, hi⟩ := transl_cons_inv tr
      obtain ⟨i, rfl, _, instr⟩ := transl_tailcall_inv hi
      cases step with
      | exec_Mtailcall _ _ _ _ _ _ _ _ _ f' callee m' find hfun loadSP loadRA free =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        obtain ⟨tm', free', ext'⟩ := Mem.free_parallel_extends ext free
        obtain ⟨defSP, defRA⟩ := valid.defined
        obtain ⟨t, leave, next, lr, tsp, kept⟩ := restore_steps abi rel loc sp
          (load_defined_extends ext loadSP defSP) (load_defined_extends ext loadRA defRA) free'
        have agree' : Agree ms t := fun r => by rw [kept]; exact agree r
        have jump : Step abi rel (LCC.Genv.globalenv tp) (.State t tm') E0
            (.State (Asm.set t .PC (.Vptr callee POfs.zero)) tm') :=
          next.step abi (fun tf => instr _ _ rel ms t callee (symbols_preserved trprog)
            agree' find tf tm')
        refine ⟨_, plus_star_trans _ leave (star_one _ jump) rfl,
          .entry valid (coverage enabled callee) rfl tsp lr ?_ ext'⟩
        intro r
        simpa [Asm.set, (preg_not_reserved r).2.2.2.2] using agree' r
    | @call sg ros c enabled tail =>
      obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
      obtain ⟨i, rfl, _, instr⟩ := transl_call_inv hi
      cases step with
      | exec_Mcall _ _ _ _ _ _ _ _ f' callee ra find hfun hra =>
        have he : f' = f := LCC.Fundef.Internal.inj (Option.some.inj (hfun.symm.trans fn))
        subst f'
        rw [returns enabled] at hra
        obtain ⟨ra', unique, returnPC, resume⟩ := call_site trprog fn hk loc pc
        have h := (unique ra).mp hra
        subst ra'
        let t := Asm.set (Asm.set rs (.IR .X30) (Val.offset_ptr (rs .PC) POfs.one))
          .PC (.Vptr callee POfs.zero)
        have hs : Step abi rel (LCC.Genv.globalenv tp) (.State rs tm) E0 (.State t tm) :=
          loc.step abi (fun tf => instr _ _ rel ms rs callee
            (symbols_preserved trprog) agree find tf tm)
        refine ⟨_, plus_one _ hs, .entry (.push valid fn body tail hk resume) (coverage enabled callee)
          rfl sp returnPC ?_ ext⟩
        intro r
        simpa [t, Asm.set, (preg_not_reserved r).2.2.2.2, (preg_not_reserved r).2.2.1] using agree r
  | done valid pc sp agree ext =>
    right
    cases step
    cases valid with
    | push stack fn body good tr resume =>
      exact ⟨Nat.zero_lt_succ 0, rfl, .run stack fn body good tr (resume _ pc) sp ⟨_, pc⟩ agree ext (by simp)⟩

theorem supported_forward [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {calls : Bool}
    (tr : transf_program syms p = .ok tp)
    (main : ∀ fb, LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some fb →
      Eligible calls p fb)
    (coverage : calls = true → ∀ fb, Eligible calls p fb)
    (returns : calls = true → ret = return_address_offset syms) :
    ForwardSimulation (Mach.semantics abi ret p) (Asm.semantics abi rel tp) := by
  have h := transf_program_match tr
  refine forward_simulation_star (senv_preserved h).2.1 (IntegerMatch calls syms p tp) ?_ ?_ measure ?_
  · intro s init
    cases init with
    | initial_state_intro b m hm hb =>
      obtain ⟨rs, start, pc, sp, ra⟩ := match_initial h hm hb
      exact ⟨_, start, .entry .nil (main b hb) pc sp ra (fun _ => .lessdef_undef _)
        (Mem.extends_refl _)⟩
  · exact fun _ _ _ hm hf => hm.final hf
  · exact fun _ _ _ hs _ hm => IntegerMatch.step rel h coverage returns hs hm

theorem calls_forward [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    (tr : transf_program syms p = .ok tp) (coverage : ∀ fb, Eligible true p fb) :
    ForwardSimulation (Mach.semantics abi (return_address_offset syms) p) (Asm.semantics abi rel tp) :=
  supported_forward abi _ rel tr (fun fb _ => coverage fb) (fun _ => coverage) (fun _ => rfl)

theorem calls_backward [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    (tr : transf_program syms p = .ok tp) (coverage : ∀ fb, Eligible true p fb) :
    BackwardSimulation (Mach.semantics abi (return_address_offset syms) p) (Asm.semantics abi rel tp) :=
  forward_to_backward_simulation _ _ (calls_forward abi rel tr coverage)
    (Mach.semantics_receptive abi _ p) (semantics_determinate abi rel tp)

theorem translated_eligible {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    (tr : transf_program syms p = .ok tp) : ∀ fb, Eligible true p fb := by
  intro fb f fn
  obtain ⟨tf, _, ht⟩ := functions_translated (transf_program_match tr) fn
  cases h : transf_function syms f with
  | error msg =>
    simp only [transf_fundef, transf_partial_fundef, h, Res.bind_def, Res.bind] at ht
    contradiction
  | ok tf' =>
    obtain ⟨_, code, _⟩ := transf_function_inv h
    exact .of_translation code

/-- Whole-program Mach to unexpanded AArch64 Asm simulation. The
    return-address relation uses translated suffix lengths. -/
theorem transf_program_correct [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    (tr : transf_program syms p = .ok tp) :
    ForwardSimulation (Mach.semantics abi (return_address_offset syms) p) (Asm.semantics abi rel tp) :=
  calls_forward abi rel tr (translated_eligible tr)

theorem transf_program_backward [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program}
    (tr : transf_program syms p = .ok tp) :
    BackwardSimulation (Mach.semantics abi (return_address_offset syms) p) (Asm.semantics abi rel tp) :=
  calls_backward abi rel tr (translated_eligible tr)

theorem integer_forward [ExternalCalls] (abi : Archi.AbiKind)
    (ret : Mach.Function → Mach.code → Ptrofs → Prop) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {fb : Block} {f : Mach.Function}
    (tr : transf_program syms p = .ok tp)
    (main : LCC.Genv.find_symbol (LCC.Genv.globalenv p) p.prog_main = some fb)
    (fn : LCC.Genv.find_funct_ptr (LCC.Genv.globalenv p) fb = some (.Internal f))
    (body : IntegerCode f.fn_code) :
    ForwardSimulation (Mach.semantics abi ret p) (Asm.semantics abi rel tp) := by
  refine supported_forward abi ret rel (calls := false) tr ?_ (by simp) (by simp)
  intro b hb g hg
  have he : b = fb := Option.some.inj (hb.symm.trans main)
  subst b
  have hf : g = f := LCC.Fundef.Internal.inj (Option.some.inj (hg.symm.trans fn))
  subst g
  exact body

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
