/- Mach stack parameters read from the parent frame, with or without
   the code generator's cached X15 frame pointer. -/
import LCC.AArch64.AsmCall

namespace LCC.AArch64.Asmgen
open Asm Smallstep

theorem transl_getparam_inv {syms : Symbols} {f : Mach.Function} {before : Bool}
    {ofs : Ptrofs} {ty : Typ} {dst : Mreg} {k ac : Code}
    (tr : transl_instr syms f (.Mgetparam ofs ty dst) before k = .ok ac) :
    ∃ c, loadind (.RR1 .X15) ofs ty dst k = .ok c ∧
      ac = if before then c else loadptr .XSP f.fn_link_ofs .X15 c := by
  simp only [transl_instr, Res.bind_def, Res.pure_def] at tr
  cases h : loadind (.RR1 .X15) ofs ty dst k <;> simp only [h, Res.bind] at tr <;>
    try contradiction
  exact ⟨_, rfl, (Res.ok.inj tr).symm⟩

theorem parent_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {ms : Mach.regset} {m tm : Mem} {link : Ptrofs}
    {k : Code} {b : Block} {p : Ptrofs} {before : Bool} {parent : Val}
    (loc : Located ge rs (if before then k else loadptr .XSP link .X15 k))
    (sp : rs .SP = .Vptr b p) (cached : before = true → rs (.IR .X15) = parent)
    (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (load : Mach.load_stack m (.Vptr b p) Tptr link = some parent) (defined : parent ≠ .Vundef) :
    ∃ t, Star (Step abi rel) ge (.State rs tm) E0 (.State t tm) ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧ t (.IR .X15) = parent ∧
      Agree (Mach.Regmap.set .R15 .Vundef ms) t := by
  cases before with
  | true =>
    refine ⟨_, .refl _, loc, rfl, (fun _ h => h), cached rfl, ?_⟩
    intro r
    by_cases he : r = .R15
    · subst r
      exact .lessdef_undef _
    · simpa [Mach.Regmap.set, he] using agree r
  | false =>
    have tr : loadind .XSP link Tptr .R15 k = .ok (loadptr .XSP link .X15 k) := rfl
    obtain ⟨t, run, next, tsp, same, kept, agree'⟩ :=
      loadind_steps abi rel (by decide) tr loc sp agree ext load
    refine ⟨_, plus_star _ run, next, tsp, same, ?_, ?_⟩
    · have val : Val.lessdef parent (t (.IR .X15)) := agree' .R15
      cases val
      · rfl
      · exact False.elim (defined rfl)
    · intro r
      by_cases he : r = .R15
      · subst r
        exact .lessdef_undef _
      · simpa [Mach.Regmap.set, he, kept r he] using agree r

theorem getparam_steps [ExternalCalls] (abi : Archi.AbiKind) (rel : Relocation)
    {ge : Asm.Genv} {rs : Regset} {ms : Mach.regset} {m tm : Mem} {ofs : Ptrofs}
    {ty : Typ} {dst : Mreg} {k ac : Code} {b : Block} {p : Ptrofs} {v parent : Val}
    {syms : Symbols} {f : Mach.Function} {before : Bool}
    (tr : transl_instr syms f (.Mgetparam ofs ty dst) before k = .ok ac)
    (loc : Located ge rs ac) (sp : rs .SP = .Vptr b p)
    (cached : before = true → rs (.IR .X15) = parent)
    (agree : Agree ms rs) (ext : Mem.«extends» m tm)
    (link : Mach.load_stack m (.Vptr b p) Tptr f.fn_link_ofs = some parent)
    (load : Mach.load_stack m parent ty ofs = some v) :
    ∃ t, Plus (Step abi rel) ge (.State rs tm) E0 (.State t tm) ∧
      Located ge t k ∧ t .SP = rs .SP ∧ SameBlock rs t ∧
      (it1_is_parent before (.Mgetparam ofs ty dst) = true → t (.IR .X15) = parent) ∧
      Agree (Mach.Regmap.set dst v (Mach.Regmap.set temp_for_parent_frame .Vundef ms)) t := by
  obtain ⟨c, arg, rfl⟩ := transl_getparam_inv tr
  cases parent <;> try (change (none : Option Val) = some v at load; cases load)
  obtain ⟨t, prep, atArg, tsp, same, x15, agree'⟩ :=
    parent_steps abi rel loc sp cached agree ext link (by simp)
  obtain ⟨u, run, next, usp, same', kept, agree''⟩ :=
    loadind_steps abi rel (by decide) arg atArg x15 agree' ext load
  refine ⟨_, star_plus_trans _ prep run rfl, next, usp.trans tsp,
    (fun fb h => same' fb (same fb h)), ?_, agree''⟩
  intro h
  have ne : Mreg.R15 ≠ dst := Ne.symm (by simpa [it1_is_parent] using h)
  exact (kept .R15 ne).trans x15

end LCC.AArch64.Asmgen
