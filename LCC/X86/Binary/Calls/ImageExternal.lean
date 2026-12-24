/- Validate a linked image alone, for programs which call external
   functions. These are the functions which the image imports by name and
   calls through its linkage table. -/
import LCC.X86.Binary.Calls.Image
import LCC.X86.Binary.Calls.External

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf
open AsmexpandProof.Open (Meaning)

theorem Image.Table.entire {u : Image} {T V} (h : u.Table T V) (names : (prog_defs_names u.program).Nodup) :
    Whole u.program V := by
  intro b g hg
  obtain ⟨id,hm,hs⟩ := symbol_of names (Genv.find_var_info_iff.mp hg)
  have : id ∈ variableIds u.program := List.mem_map.mpr ⟨(id,.Gvar g),List.mem_filter.mpr ⟨hm,rfl⟩,rfl⟩
  rw [← h.whole] at this
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp this
  refine ⟨v,hv,?_⟩
  have := (h.variable v hv).symbol
  rw [hs] at this
  exact (Option.some.inj this).symm

/-- One execution of the expanded Asm within the given number of steps, with
    this meaning of the external functions, shows the conditions of guarded
    lines. The result is its stack depth. -/
def checkImageWith (F : Meaning) (name : Ident → String) (p : Asm.program) (exe : ByteArray) (fuel : Nat) :
    Option Nat :=
  if Header exe true ∧ Loadable exe ∧ Image.Shape name p then
    (Image.table ⟨name,p,exe⟩).bind fun t => External.survey (guarded t.1 t.2 (Genv.globalenv p)) F p fuel
  else none

theorem checkImageWith_sound {F name p exe fuel depth} (h : checkImageWith F name p exe fuel = some depth) :
    Header exe true ∧ Loadable exe ∧ Image.Shape name p ∧ ∃ T V, Image.table ⟨name,p,exe⟩ = some (T,V) ∧
      Image.Table ⟨name,p,exe⟩ T V ∧ External.Enough F p depth ∧ External.Safe F p T V := by
  unfold checkImageWith at h
  split at h <;> try contradiction
  next hv =>
  obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨hv.1,hv.2.1,hv.2.2,t.1,t.2,hs,Image.table_sound hs,External.survey_safe h⟩

/-- Statement for integration. The behavior of the expanded program fixes
    addresses, events and result for every caller, load address and choice of
    undefined flags, with all external functions of this meaning. -/
theorem checkImageWith_terminates {F name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageWith F name p exe fuel = some depth)
    (hb : ProgramBehaves (Open.semantics F p) (.Terminates tr n)) :
    ∃ pcs, Answers F (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨_,_,hn,T,V,_,h,hd,hs⟩ := checkImageWith_sound hc
  exact External.terminates h.lists h.toLinked (h.entire hn.2.2.2.1) hb hd hs

/-- Without guarded lines no execution is needed, and any other meaning of
    the external functions is as good. -/
theorem checkImage_answers {F name p exe} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImage name p exe = true)
    (hb : ProgramBehaves (Open.semantics F p) (.Terminates tr n)) (hd : External.Enough F p depth) :
    ∃ pcs, Answers F (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨_,_,hn,T,V,_,h,hs⟩ := checkImage_sound hc
  exact External.terminates h.lists h.toLinked (h.entire hn.2.2.2.1) hb hd (.closed hs)

theorem checkImageWith_inhabited {F name p exe fuel k} (hc : checkImageWith F name p exe fuel = some k)
    {bias depth sp ra : Nat} (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImageWith_sound hc
  exact h.lists.inhabited h.toLinked still low room high hra s

end LCC.Binary.Calls
