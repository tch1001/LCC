/- Flat Mach is simulated by expanded assembly. -/
import LCC.ARM.FlatSteps
import LCC.ARM.ExpandedInline

namespace LCC.ARM.Flat
open Asm Asmexpand Preg Asmgen Expanded

variable [Offsets] [Caller] {cfg : Config} {ge : Mach.genv} {te xe : Genv Asm.Fundef} {ext : ExternalCall}
  {fb : Block} {sp : Val} {rs : Mach.regset} {r : Regs} {m m' tm : Mem}
  {c : Mach.Code} {k : Asm.Code} {n : Nat} {f : Mach.Function} {tf xf : Asm.Function} {s : Stack}
  {sg sg' : Signature} {ofs : Ptrofs} {ra v : Val} {vs : List Val} {tr : Trace} {ef : ExternalFunction}

theorem resume_step (same : resultCopies cfg sg' = resultCopies cfg sg)
    (hm : MatchX cfg ge te xe (.Return (.frame fb sp ra sg c s) sg' rs m) ⟨r,tm⟩) :
    ∃ j t, Runs cfg xe j ⟨r,tm⟩ t ∧
      MatchX cfg ge te xe (.State s fb sp c (cross (resultCopies cfg sg) rs) m) t := by
  cases hm with
  | ret stack pc hsp res mem =>
  cases stack with
  | @frame _ _ _ _ _ _ f tf xf n _ p rest built under site ret back le code after =>
  have e : fixup_result cfg .incoming sg' = fixup_result cfg .incoming sg := by
    unfold fixup_result; rw [same]
  rw [e,same] at res
  have ret : arrive xe (Stack.ra (.frame fb sp ra sg c s)) = Vptr fb (I32.repr p) := by
    simp only [Stack.ra,ret,arrive,built.here.xfind,back]
  obtain ⟨run,_,_⟩ := run_copies built.here emit_copies r tm (pc.trans ret) le code
  change Runs _ _ _ _ ⟨Regs.at _ (Vptr fb (I32.repr ((p + (fixup_result cfg .incoming sg).length : Nat) : Int))),_⟩ at run
  rw [← after] at run
  refine ⟨_,_,run,.state rest built under site (at_pc (rs := (moves (fixup_result cfg .incoming sg) r).rs)) (at_agree ⟨?_,res⟩) nofun mem⟩
  exact (moves_rest (result_ordered cfg sg) .incoming r (fun j _ => by unfold coreReg; split <;> nofun)
    (by intro _ _ h; cases h)).trans hsp

theorem external_step (env : Env cfg ge te xe) (compat : ExternalCompatible ext)
    (hm : MatchX cfg ge te xe (.Call s fb rs m) ⟨r,tm⟩)
    (find : ge.find_funct_ptr fb = some (.External ef))
    (ha : Mach.extcall_arguments cfg (cross (argumentCopies cfg (ef_sig ef)) rs) m s.sp (ef_sig ef) = some vs)
    (call : ext ef ge.toSenv vs m tr v m') :
    ∃ t, Expanded.Step cfg xe ext ⟨r,tm⟩ tr t ∧
      MatchX cfg ge te xe (.Return s (ef_sig ef) (Mach.set_pair (loc_result cfg (ef_sig ef)) v
        (Mach.undef_caller_save_regs (cross (argumentCopies cfg (ef_sig ef)) rs))) m') t := by
  cases hm with
  | call stack pc lr sp₀ args mem =>
  have ir : ∀ {dir : Direction} {xs : List Copy} {i : Ireg} (r : Regs), Ordered xs → (i = .IR13 ∨ i = .IR14) →
      (moves (emitCopies dir xs) r).rs (IR i) = r.rs (IR i) := by
    intro dir xs i r ho hi
    exact moves_rest ho dir r (fun j _ => by unfold coreReg; rcases hi with rfl|rfl <;> split <;> nofun) nofun
  have ag : Agree (cross (argumentCopies cfg (ef_sig ef)) rs) s.sp
      (moves (fixup_arguments cfg .incoming (ef_sig ef)) r).rs :=
    ⟨(ir r (argument_ordered _ _) (.inl rfl)).trans sp₀,args _ find⟩
  obtain ⟨tvs,ta,ld⟩ := extcall_arguments_match ag mem ha
  obtain ⟨tv,tm',tc,result,mem'⟩ := compat _ _ _ _ _ _ _ _ _ call ld mem
  rw [← env.senv] at tc
  refine ⟨_,.external pc (env.external find) rfl ta tc,?_⟩
  have ag' := (ag.caller.set_pair (loc_result cfg (ef_sig ef)) result).set_pc (arrive xe (r.rs (IR .IR14)))
  refine .ret stack ?_ ?_ (cross_moves (result_ordered cfg (ef_sig ef)) ag'.data) mem'
  · refine (moves_rest (result_ordered cfg (ef_sig ef)) .outgoing _ (by intro _ _ h; cases h) (by intro _ _ h; cases h)).trans ?_
    simp only [Regs.of,set_same]; exact congrArg (arrive xe) lr
  · exact (ir _ (result_ordered _ _) (.inl rfl)).trans ag'.stack

theorem builtin_step (env : Env cfg ge te xe) (known : Events.Known cfg ext) (compat : ExternalCompatible ext)
    {args : List (BuiltinArg Mreg)} {res : BuiltinRes Mreg}
    (hm : MatchX cfg ge te xe (.State s fb sp (.Mbuiltin ef args res :: c) rs m) ⟨r,tm⟩)
    (ha : args.mapM (eval_builtin_arg cfg ge.symbols rs sp m) = some vs)
    (call : ext ef ge.toSenv vs m tr v m') :
    ∃ t, Acts cfg xe ext tr ⟨r,tm⟩ t ∧ MatchX cfg ge te xe
      (.State s fb sp c (Mach.set_res res v (Mach.undef_regs (destroyed_by_builtin ef) rs)) m') t := by
  cases hm with
  | @state _ _ _ _ _ _ g tf xf ep n _ _ _ stack built under site pc ag _ mem =>
  obtain ⟨body,le,hc⟩ := site
  rw [transl_code] at body
  obtain ⟨k,hk',e⟩ := Res.bind_inversion body
  simp only [transl_instr,Res.ok.injEq] at e
  subst e
  obtain ⟨tvs,ta,ld⟩ := builtin_arguments_match ag mem ha
  rw [← env.senv] at call
  rw [← env.first.symbols,← env.symbols] at ta
  have H := built.here
  obtain ⟨a,hx,code,next⟩ := H.layout.head hc
  have lt : n < tf.fn_code.length := by
    have := congrArg List.length hc
    simp at this; omega
  obtain ⟨tv,rs',tm',lv,mem',meets,b,run⟩ := inline_run H known compat (lbl := label_at tf n) hx ta call ld mem
    (by intro e he; obtain ⟨_,_,rfl⟩ := List.mem_map.mp he; exact data_arg _) (data_res res)
    (by rintro u w rfl no; exact H.layout.own_label hc hx no)
    ⟨pc,H.layout.bound hc,code⟩
  obtain ⟨odd',run⟩ := run r.odd
  have hsp : sp ≠ Vundef := by obtain ⟨_,_,_,e⟩ := under; rw [e]; simp
  refine ⟨_,run,.state (n := n+1) stack built under ⟨hk',lt,by rw [← List.drop_drop,hc]; rfl⟩ ?_
      (meets.agree ((ag.builtin _).set_res _ lv) hsp) nofun mem'⟩
  rw [pc_at,next]; exact b.pc

/-- A builtin can expand into no code. -/
def measure : Flat.State → Nat
  | .Return (.frame _ _ _ _ c _) .. => c.length + 1
  | .Return .. => 1
  | .State _ _ _ c .. => c.length
  | _ => 0

theorem step (env : Env cfg ge te xe) (known : Events.Known cfg ext) (compat : ExternalCompatible ext)
    {s s' : Flat.State} {t : Expanded.State} (h : Step cfg ext (returns cfg) ge s tr s')
    (hm : MatchX cfg ge te xe s t) :
    ∃ t', MatchX cfg ge te xe s' t' ∧
      ((tr = [] ∧ ∃ j, Runs cfg xe j t t' ∧ (0 < j ∨ measure s' < measure s)) ∨
        ∃ i j u u', Runs cfg xe i t u ∧ Expanded.Step cfg xe ext u tr u' ∧ Runs cfg xe j u' t') := by
  obtain ⟨r,tm⟩ := t
  cases h with
  | plain hp h =>
    obtain ⟨j,t,pos,run,mt⟩ := plain_step env.first hp h hm
    exact ⟨t,mt,.inl ⟨rfl,j,run,.inl pos⟩⟩
  | call addr find sig free back =>
    obtain ⟨j,t,pos,run,mt⟩ := call_step env hm addr find sig free back
    exact ⟨t,mt,.inl ⟨rfl,j,run,.inl pos⟩⟩
  | tailcall addr find sig free link saved =>
    obtain ⟨j,t,pos,run,mt⟩ := tailcall_step env hm addr find sig free link saved
    exact ⟨t,mt,.inl ⟨rfl,j,run,.inl pos⟩⟩
  | builtin ha call =>
    obtain ⟨t,run,mt⟩ := builtin_step env known compat hm ha call
    refine ⟨t,mt,?_⟩
    rcases run with ⟨e,j,run⟩|run
    · exact .inl ⟨e,j,run,.inr (by simp [measure])⟩
    · exact .inr run
  | ret find link saved =>
    obtain ⟨j,t,pos,run,mt⟩ := return_step hm find link saved
    exact ⟨t,mt,.inl ⟨rfl,j,run,.inl pos⟩⟩
  | enter find fixed hsp link saved =>
    obtain ⟨j,t,pos,run,mt⟩ := enter_step env hm find fixed hsp link saved
    exact ⟨t,mt,.inl ⟨rfl,j,run,.inl pos⟩⟩
  | external find hrs ha call =>
    subst hrs
    obtain ⟨t,run,mt⟩ := external_step env compat hm find ha call
    exact ⟨t,mt,.inr ⟨0,0,_,_,.refl _,run,.refl _⟩⟩
  | resume same =>
    obtain ⟨j,t,run,mt⟩ := resume_step same hm
    exact ⟨t,mt,.inl ⟨rfl,j,run,.inr (by simp [measure])⟩⟩

end LCC.ARM.Flat
