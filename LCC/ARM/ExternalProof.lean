/- Simulation of ARM builtins and external calls under an explicit
   compatibility requirement on the external semantics. -/
import LCC.ARM.ExternalArguments

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction

/-- The external relation must admit the same observable events when its
    arguments and byte memory become more defined. It must return related
    values and memories. Both call sites use the same symbol environment. -/
def ExternalCompatible (ext : ExternalCall) : Prop :=
  ∀ ef se args m tr v m' targs tm, ext ef se args m tr v m' →
    ListForall2 Lessdef args targs → Extends m tm →
    ∃ tv tm', ext ef se targs tm tr tv tm' ∧ Lessdef v tv ∧ Extends m' tm'

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef}
  {ms : Mach.regset} {rs : Regset} {m tm m' : Mem} {sp v tv : Val}
  {s : List Mach.Stackframe} {fb : Block} {c : Mach.Code} {ext : ExternalCall}
  {ef : ExternalFunction} {vs : List Val} {tr : Trace}

theorem Agree.set (ag : Agree ms sp rs) (r : Mreg) (ld : Lessdef v tv) :
    Agree (Mach.Regmap.set r v ms) sp (Asm.set rs (preg_of r) tv) := by
  refine ⟨(set_other rs _ tv _ (Ne.symm (preg_of_data r).2.1)).trans ag.stack, ?_⟩
  intro t
  by_cases eq : t = r
  · subst t; simpa only [Mach.Regmap.set,↓reduceIte,set_same] using ld
  · rw [set_other _ _ _ _ (fun h => eq (preg_of_injective h))]
    simpa only [Mach.Regmap.set,eq,↓reduceIte] using ag.data t

theorem Agree.set_pair (ag : Agree ms sp rs) (p : Rpair Mreg) (ld : Lessdef v tv) :
    Agree (Mach.set_pair p v ms) sp (Asm.set_pair (map_rpair preg_of p) tv rs) := by
  cases p with
  | One r => exact ag.set r ld
  | Twolong hi lo => exact (ag.set hi ld.hi).set lo ld.lo

theorem Agree.set_res (ag : Agree ms sp rs) (p : BuiltinRes Mreg) (ld : Lessdef v tv) :
    Agree (Mach.set_res p v ms) sp (Asm.set_res (map_builtin_res preg_of p) tv rs) := by
  induction p generalizing ms rs v tv with
  | BR r => exact ag.set r ld
  | BR_none => exact ag
  | BR_splitlong _ _ ih1 ih2 => exact ih2 (ih1 ag ld.hi) ld.lo

theorem Agree.set_pc (ag : Agree ms sp rs) (pc : Val) :
    Agree ms sp (Asm.set rs PC pc) := by
  refine ⟨ag.stack, ?_⟩
  intro r
  rw [set_other _ _ _ _ (preg_of_data r).1]
  exact ag.data r

theorem Agree.caller (ag : Agree ms sp rs) :
    Agree (Mach.undef_caller_save_regs ms) sp (Asm.undef_caller_save_regs rs) := by
  constructor
  · simpa [Asm.undef_caller_save_regs,SP] using ag.stack
  · intro r
    unfold Mach.undef_caller_save_regs
    split
    next yes =>
      have mem : preg_of r ∈ (all_mregs.filter is_callee_save).map preg_of :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨all_mregs_complete _,yes⟩)
      rw [Asm.undef_caller_save_regs, if_pos (.inr mem)]
      exact ag.data r
    · exact .inl rfl

theorem undef_preserve {p : Preg} {xs : List Preg} (h : p ∉ xs) :
    Asm.undef_regs xs rs p = rs p := by
  induction xs generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [Asm.undef_regs, ih h.2, set_other _ _ _ _ h.1]

theorem Agree.builtin (ag : Agree ms sp rs) (xs : List Mreg) :
    Agree (Mach.undef_regs xs ms) sp (Asm.undef_regs (IR RA :: xs.map preg_of) rs) := by
  constructor
  · rw [undef_preserve]; exact ag.stack
    simp only [List.mem_cons,not_or]
    exact ⟨by decide, fun h => by
      obtain ⟨r,_,eq⟩ := List.mem_map.mp h
      exact (preg_of_data r).2.1 eq⟩
  · intro r
    by_cases inxs : r ∈ xs
    · exact .inl (Mach.undef_regs_same _ _ _ inxs)
    · rw [Mach.undef_regs_other _ _ _ inxs, undef_preserve]
      · exact ag.data r
      simp only [List.mem_cons,not_or]
      exact ⟨(preg_of_data r).2.2.1, fun h => by
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
        exact inxs (preg_of_injective eq ▸ ht)⟩

theorem set_res_pc (p : BuiltinRes Mreg) (tv : Val) (rs : Regset) :
    Asm.set_res (map_builtin_res preg_of p) tv rs PC = rs PC := by
  induction p generalizing tv rs with
  | BR r => exact set_other _ _ _ _ (Ne.symm (preg_of_data r).1)
  | BR_none => rfl
  | BR_splitlong _ _ ih1 ih2 =>
    simp only [map_builtin_res,Asm.set_res,ih2,ih1]

theorem exec_Mbuiltin {args : List (BuiltinArg Mreg)} {res : BuiltinRes Mreg}
    (env : EnvMatch cfg ge te) (se : te.toSenv = ge.toSenv) (compat : ExternalCompatible ext)
    (hm : ExtMatch cfg ge te (.State s fb sp (.Mbuiltin ef args res :: c) ms m) ⟨rs,tm⟩)
    (ha : args.mapM (eval_builtin_arg cfg ge.symbols ms sp m) = some vs)
    (call : ext ef ge.toSenv vs m tr v m') :
    ∃ t, Asm.Step cfg te ext ⟨rs,tm⟩ tr t ∧ ExtMatch cfg ge te
      (.State s fb sp c (Mach.set_res res v (Mach.undef_regs (destroyed_by_builtin ef) ms)) m') t := by
  obtain ⟨mem,live,states⟩ := hm
  simp only [state_mem, with_mem] at mem states
  cases states with
  | state stack find trfn body pc ag _ =>
    rw [transl_code] at body
    obtain ⟨k,hk,gen⟩ := Res.bind_inversion body
    simp only [transl_instr] at gen
    cases gen
    obtain ⟨tvs,ta,ld⟩ := builtin_arguments_match ag mem ha
    obtain ⟨tv,tm',tc,result,mem'⟩ := compat _ _ _ _ _ _ _ _ _ call ld mem
    rw [← se] at tc
    rw [← env.symbols] at ta
    refine ⟨_, .builtin pc.fetch_head ta tc, mem', live,
      .state stack find trfn hk (pc.next ?_) (((ag.builtin _).set_res _ result).set_pc _) ?_⟩
    · rw [nextinstr,set_same,set_res_pc,undef_preserve]
      simp only [List.mem_cons,not_or]
      exact ⟨by decide,fun h => by
        obtain ⟨r,_,eq⟩ := List.mem_map.mp h
        exact (preg_of_data r).1 eq⟩
    · intro h; contradiction

theorem exec_function_external
    (env : EnvMatch cfg ge te) (se : te.toSenv = ge.toSenv) (compat : ExternalCompatible ext)
    (hm : ExtMatch cfg ge te (.Callstate s fb ms m) ⟨rs,tm⟩)
    (find : ge.find_funct_ptr fb = some (.External ef))
    (ha : Mach.extcall_arguments cfg ms m (Mach.parent_sp s) (ef_sig ef) = some vs)
    (call : ext ef ge.toSenv vs m tr v m') :
    ∃ t, Asm.Step cfg te ext ⟨rs,tm⟩ tr t ∧ ExtMatch cfg ge te
      (.Returnstate s (Mach.set_pair (loc_result cfg (ef_sig ef)) v
        (Mach.undef_caller_save_regs ms)) m') t := by
  obtain ⟨mem,live,states⟩ := hm
  simp only [state_mem, with_mem] at mem states
  cases states with
  | call stack ag pc lr =>
    obtain ⟨tfd,tf,g⟩ := env.funcs _ _ find
    change Res.ok (Fundef.External ef) = _ at g
    cases g
    obtain ⟨tvs,ta,ld⟩ := extcall_arguments_match ag mem ha
    obtain ⟨tv,tm',tc,result,mem'⟩ := compat _ _ _ _ _ _ _ _ _ call ld mem
    rw [← se] at tc
    exact ⟨_, .external_fn pc tf ta tc, mem',live,
      .ret stack ((ag.caller.set_pair _ result).set_pc _) lr⟩

end LCC.ARM.Asmgen
