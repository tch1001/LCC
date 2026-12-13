/- Transfer of builtin arguments, results, register clobbers and traces. -/
import LCC.AArch64.AsmBranches

namespace LCC.AArch64.Asmgen
open Asm Smallstep

private theorem builtin_arg {ge : Senv.T} {rs : Regset} {sp : Val} {m : Mem}
    {arg : BuiltinArg Mreg} {v : Val}
    (h : EvalBuiltinArg ge (rs ∘ preg_of) sp m arg v) :
    EvalBuiltinArg ge rs sp m (map_builtin_arg preg_of arg) v := by
  induction h with
  | eval_BA r => exact .eval_BA (preg_of r)
  | eval_BA_int n => exact .eval_BA_int n
  | eval_BA_long n => exact .eval_BA_long n
  | eval_BA_float n => exact .eval_BA_float n
  | eval_BA_single n => exact .eval_BA_single n
  | eval_BA_addrstack ofs => exact .eval_BA_addrstack ofs
  | eval_BA_loadstack chunk ofs v h => exact .eval_BA_loadstack chunk ofs v h
  | eval_BA_addrglobal id ofs => exact .eval_BA_addrglobal id ofs
  | eval_BA_loadglobal chunk id ofs v h => exact .eval_BA_loadglobal chunk id ofs v h
  | eval_BA_splitlong _ _ _ _ _ _ hi lo => exact .eval_BA_splitlong _ _ _ _ hi lo
  | eval_BA_addptr _ _ _ _ _ _ lhs rhs => exact .eval_BA_addptr _ _ _ _ lhs rhs

theorem builtin_args {ge : Senv.T} {ms : Mach.regset} {rs : Regset} {m tm : Mem}
    {args : List (BuiltinArg Mreg)} {vs : List Val} (agree : Agree ms rs)
    (ext : Mem.«extends» m tm) (h : EvalBuiltinArgs ge ms (rs .SP) m args vs) :
    ∃ ws, EvalBuiltinArgs ge rs (rs .SP) tm (args.map (map_builtin_arg preg_of)) ws ∧
      Val.lessdef_list vs ws := by
  induction h with
  | nil => exact ⟨[], .nil, .lessdef_list_nil⟩
  | cons h _ ih =>
    obtain ⟨v, arg, le⟩ := eval_builtin_arg_lessdef (e₂ := rs ∘ preg_of) agree ext h
    obtain ⟨ws, args, les⟩ := ih
    exact ⟨v :: ws, .cons (builtin_arg arg) args, .lessdef_list_cons le les⟩

private theorem undef_preserved {p : Preg} (l : List Preg) (rs : Regset) (hn : p ∉ l) :
    undef_regs l rs p = rs p := by
  induction l generalizing rs with
  | nil => rfl
  | cons a l ih =>
    have h : p ≠ a ∧ p ∉ l := by simpa using hn
    change undef_regs l (Asm.set rs a .Vundef) p = _
    rw [ih _ h.2, Asm.set, if_neg h.1]

theorem builtin_clobbers {ms : Mach.regset} {rs : Regset} (agree : Agree ms rs) (l : List Mreg) :
    let t := undef_regs (.IR .X16 :: .IR .X30 :: l.map preg_of) rs
    t .PC = rs .PC ∧ t .SP = rs .SP ∧ Agree (Mach.undef_regs l ms) t := by
  refine ⟨undef_preserved _ _ ?_, undef_preserved _ _ ?_, ?_⟩
  · simp [List.mem_map, fun r => (preg_not_reserved r).2.2.2.2]
  · simp [List.mem_map, fun r => (preg_not_reserved r).2.2.2.1]
  · intro r
    by_cases h : r ∈ l
    · rw [Mach.undef_regs_same r l ms h]
      exact .lessdef_undef _
    · rw [Mach.undef_regs_other r l ms h, undef_preserved]
      · exact agree r
      · simp only [List.mem_cons, List.mem_map, not_or]
        exact ⟨(preg_not_reserved r).1, (preg_not_reserved r).2.2.1,
          fun ⟨_, hr, he⟩ => h (preg_of_injective he ▸ hr)⟩

theorem builtin_result (res : BuiltinRes Mreg) {ms : Mach.regset} {rs : Regset} {v w : Val}
    (agree : Agree ms rs) (le : Val.lessdef v w) :
    let t := set_res (map_builtin_res preg_of res) w rs
    t .PC = rs .PC ∧ t .SP = rs .SP ∧ Agree (Mach.set_res res v ms) t := by
  induction res generalizing ms rs v w with
  | BR_none => exact ⟨rfl, rfl, agree⟩
  | BR dst =>
    dsimp only [map_builtin_res, set_res, Mach.set_res]
    refine ⟨?_, ?_, ?_⟩
    · simp [Asm.set, Ne.symm (preg_not_reserved dst).2.2.2.2]
    · simp [Asm.set, Ne.symm (preg_not_reserved dst).2.2.2.1]
    · intro r
      by_cases h : r = dst
      · subst r
        simpa [Asm.set, Mach.Regmap.set] using le
      · have diff : preg_of r ≠ preg_of dst := fun e => h (preg_of_injective e)
        simpa [Asm.set, Mach.Regmap.set, h, diff] using agree r
  | BR_splitlong _ _ hi lo =>
    obtain ⟨pc, sp, agree'⟩ := hi agree (Val.hiword_lessdef _ _ le)
    obtain ⟨pc', sp', agree''⟩ := lo agree' (Val.loword_lessdef _ _ le)
    exact ⟨pc'.trans pc, sp'.trans sp, agree''⟩

theorem builtin_step [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {syms : Symbols} {p : Mach.program} {tp : Asm.Program} {k : Code}
    {ef : ExternalFunction} {m tm m' : Mem} {ms : Mach.regset} {rs : Regset}
    {args : List (BuiltinArg Mreg)} {res : BuiltinRes Mreg}
    {vs : List Val} {result : Val} {trace : Trace} (tr : match_prog syms p tp)
    (loc : Located (LCC.Genv.globalenv tp) rs
      (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k))
    (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (arg : EvalBuiltinArgs (LCC.Genv.to_senv (LCC.Genv.globalenv p)) ms (rs .SP) m args vs)
    (call : external_call ef (LCC.Genv.to_senv (LCC.Genv.globalenv p)) vs m trace result m') :
    ∃ t tm', Step abi rel (LCC.Genv.globalenv tp) (.State rs tm) trace (.State t tm') ∧
      Located (LCC.Genv.globalenv tp) t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧
      Agree (Mach.set_res res result (Mach.undef_regs (destroyed_by_builtin ef) ms)) t ∧
      Mem.«extends» m' tm' := by
  obtain ⟨ws, actual, le⟩ := builtin_args agree ext arg
  have actual' := eval_builtin_args_preserved (symbols_preserved tr) actual
  obtain ⟨v, tm', call', hv, ext', _⟩ :=
    (external_call_spec ef).ec_mem_extends _ _ _ _ _ _ _ _ call ext le
  have h := (external_call_spec ef).ec_symbols_preserved _ _ _ _ _ _ _ (senv_preserved tr) call'
  obtain ⟨pc, sp, agree'⟩ := builtin_clobbers agree (destroyed_by_builtin ef)
  obtain ⟨pc', sp', agree''⟩ := builtin_result res agree' hv
  obtain ⟨b, ofs, f, atPC, fn, find⟩ := loc.fetch
  let u := set_res (map_builtin_res preg_of res) v
    (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs)
  have npc : nextinstr u .PC = Val.offset_ptr (rs .PC) POfs.one := by
    change Val.offset_ptr (u .PC) POfs.one = _
    rw [show u .PC = rs .PC from pc'.trans pc]
  exact ⟨_, tm', .exec_step_builtin b ofs f ef _ _ _ _ _ _ _ _ _ atPC fn find actual' h rfl,
    loc.next npc, sp'.trans sp, same_block_next npc, agree''.next, ext'⟩

end LCC.AArch64.Asmgen
