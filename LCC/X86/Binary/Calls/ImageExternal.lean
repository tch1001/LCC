/- Validate a linked image alone, for programs which call external
   functions. These are the functions which the image imports by name and
   calls through its linkage table. -/
import LCC.X86.Binary.Calls.Image
import LCC.X86.Binary.Calls.External

namespace LCC.Binary.Calls

open Asm AsmexpandProof Elf
open AsmexpandProof.Open (Meaning)

theorem Image.Table.entire {u : Image} {H T V} (h : u.Table T V H) (names : (prog_defs_names u.program).Nodup) :
    Whole u.program V := by
  intro b g hg
  obtain ⟨id,hm,hs⟩ := symbol_of names (Genv.find_var_info_iff.mp hg)
  by_cases he : g.gvar_init = []
  · exact .inr he
  have : id ∈ ownIds u.program := List.mem_map.mpr ⟨(id,.Gvar g),List.mem_filter.mpr ⟨hm,by simpa using he⟩,rfl⟩
  rw [← h.whole] at this
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp this
  refine .inl ⟨v,hv,?_⟩
  have := (h.variable v hv).symbol
  rw [hs] at this
  exact (Option.some.inj this).symm

/-- One execution of the expanded Asm within the given number of steps, with
    this meaning of the external functions, shows the conditions of guarded
    lines. The result is its stack depth. -/
def checkImageWith (F : Meaning) (name : Ident → String) (p : Asm.program) (exe : ByteArray) (fuel : Nat) :
    Option Nat :=
  if Header exe true ∧ Loadable exe ∧ Image.Shape name p then
    (Image.table ⟨name,p,exe⟩).bind fun t => External.survey (External.passes F t.1 t.2 (Genv.globalenv p)) F p fuel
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
  rw [← Raw.semantics_nowhere] at hb
  exact External.terminates h.lists h.toLinked (h.entire hn.2.2.2.1) h.marked hb hd hs

/-- Without guarded lines no execution is needed, and any other meaning of
    the external functions is as good. -/
theorem checkImage_answers {F name p exe} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImage name p exe = true)
    (hb : ProgramBehaves (Open.semantics F p) (.Terminates tr n)) (hd : External.Enough F p depth) :
    ∃ pcs, Answers F (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨_,_,hn,T,V,_,h,hs⟩ := checkImage_sound hc
  rw [← Raw.semantics_nowhere] at hb
  exact External.terminates h.lists h.toLinked (h.entire hn.2.2.2.1) h.marked hb hd (.closed (closed_raise hs))

theorem checkImageWith_inhabited {F name p exe fuel k} (hc : checkImageWith F name p exe fuel = some k)
    {bias depth sp ra : Nat} (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,_,h,_⟩ := checkImageWith_sound hc
  exact h.lists.inhabited h.toLinked still low room high hra s

/-! ## Copies of bytes that are not a value

The compiler copies small structures with loads and stores through RCX.
`Raw.semantics` runs a load and its store in one step, at the positions given
by the marks. The checkers take the same marks. -/

def checkImageRaw (H : Raw.Marks) (name : Ident → String) (p : Asm.program) (exe : ByteArray) : Bool :=
  decide (Header exe true) && decide (Loadable exe) && decide (Image.Shape name p) &&
    match Image.table ⟨name,p,exe⟩ H with
    | some t => closed t.1 true
    | none => false

theorem checkImageRaw_sound {H name p exe} (h : checkImageRaw H name p exe = true) :
    Header exe true ∧ Loadable exe ∧ Image.Shape name p ∧
      ∃ T V, Image.Table ⟨name,p,exe⟩ T V H ∧ closed T true = true := by
  simp only [checkImageRaw, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,ht⟩ := h
  split at ht <;> try contradiction
  next t hs => exact ⟨h1,h2,h3,t.1,t.2,Image.table_sound hs,ht⟩

/-- With guarded lines, or with functions that write memory: one run shows
    the conditions. The result is its stack depth. -/
def checkImageServed (F : Service) (H : Raw.Marks) (name : Ident → String) (p : Asm.program) (exe : ByteArray)
    (fuel : Nat) : Option Nat :=
  if Header exe true ∧ Loadable exe ∧ Image.Shape name p then
    (Image.table ⟨name,p,exe⟩ H).bind fun t =>
      External.survey (External.passes F t.1 t.2 (Genv.globalenv p)) F p fuel (tableMarks t.1)
  else none

theorem checkImageServed_sound {F H name p exe fuel depth} (h : checkImageServed F H name p exe fuel = some depth) :
    Header exe true ∧ Loadable exe ∧ Image.Shape name p ∧ ∃ T V, Image.Table ⟨name,p,exe⟩ T V H ∧
      External.Enough F p depth H ∧ External.Safe F p T V H := by
  unfold checkImageServed at h
  split at h <;> try contradiction
  next hv =>
  obtain ⟨t,hs,h⟩ := Option.bind_eq_some_iff.mp h
  have ht := Image.table_sound hs
  unfold External.survey at h
  simp only [External.measure_congr fun rs => ht.recalls hv.2.2.2.2.2.1 (rs := rs)] at h
  exact ⟨hv.1,hv.2.1,hv.2.2,t.1,t.2,ht,External.survey_safe h⟩

theorem checkImageServed_terminates {F H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageServed F H name p exe fuel = some depth)
    (hb : ProgramBehaves (F.semantics H p) (.Terminates tr n)) :
    ∃ pcs, Answers F (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨_,_,hn,T,V,h,hd,hs⟩ := checkImageServed_sound hc
  exact External.terminates h.lists h.toLinked (h.entire hn.2.2.2.1) h.marked hb hd hs

theorem checkImageServed_inhabited {F H name p exe fuel k} (hc : checkImageServed F H name p exe fuel = some k)
    {bias depth sp ra : Nat} (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageServed_sound hc
  exact h.lists.inhabited h.toLinked still low room high hra s

/-- `checkImageRaw` with guarded lines, for which one run is needed. -/
def checkImageRawWith (F : Meaning) (H : Raw.Marks) (name : Ident → String) (p : Asm.program) (exe : ByteArray)
    (fuel : Nat) : Option Nat := checkImageServed F H name p exe fuel

theorem checkImageRawWith_sound {F H name p exe fuel depth} (h : checkImageRawWith F H name p exe fuel = some depth) :
    Header exe true ∧ Loadable exe ∧ Image.Shape name p ∧ ∃ T V, Image.Table ⟨name,p,exe⟩ T V H ∧
      External.Enough F p depth H ∧ External.Safe F p T V H := checkImageServed_sound h

/-- Statement for integration, for a behavior of `Raw.semantics`. -/
theorem checkImageRaw_answers {F H name p exe} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRaw H name p exe = true)
    (hb : ProgramBehaves (Raw.semantics F H p) (.Terminates tr n)) (hd : External.Enough F p depth H) :
    ∃ pcs, Answers F (Image.parts ⟨name,p,exe⟩) depth pcs tr n := by
  obtain ⟨_,_,hn,T,V,h,hs⟩ := checkImageRaw_sound hc
  exact External.terminates h.lists h.toLinked (h.entire hn.2.2.2.1) h.marked hb hd (.closed hs)

theorem checkImageRawWith_terminates {F H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageRawWith F H name p exe fuel = some depth)
    (hb : ProgramBehaves (Raw.semantics F H p) (.Terminates tr n)) :
    ∃ pcs, Answers F (Image.parts ⟨name,p,exe⟩) depth pcs tr n := checkImageServed_terminates (F := .reads F) hc hb

theorem checkImageRaw_inhabited {H name p exe} (hc : checkImageRaw H name p exe = true)
    {bias depth sp ra : Nat} (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  obtain ⟨_,_,_,T,V,h,_⟩ := checkImageRaw_sound hc
  exact h.lists.inhabited h.toLinked still low room high hra s

theorem checkImageRawWith_inhabited {F H name p exe fuel k} (hc : checkImageRawWith F H name p exe fuel = some k)
    {bias depth sp ra : Nat} (still : (Image.parts ⟨name,p,exe⟩).fixed → bias = 0)
    (low : bias ≤ 2^45) (room : 2^46 + depth ≤ sp) (high : sp + 8 < 2^64) (hra : ra < 2^64) (s : State) :
    ∃ s', Caller (Image.parts ⟨name,p,exe⟩) bias depth s' ∧ Framed sp ra s s' := by
  exact checkImageServed_inhabited hc still low room high hra s

/-! ## External functions that write memory

The meaning of the functions is a `Writer`, for instance that of `memcpy` and
`strcpy`. The run also shows that they write only where the program has data:
to variables, to blocks from `malloc` and to frames of active functions, apart
from saved registers and return addresses. -/

def checkImageWrites (W : LCC.Cparser.CSemantics.Objects.Writer) (H : Raw.Marks) (name : Ident → String) (p : Asm.program)
    (exe : ByteArray) (fuel : Nat) : Option Nat := checkImageServed (.writes W) H name p exe fuel

/-- **Statement for integration, for a behavior with functions that write.** -/
theorem checkImageWrites_terminates {W H name p exe fuel} {tr : Trace} {n : Int32} {depth : Nat}
    (hc : checkImageWrites W H name p exe fuel = some depth)
    (hb : ProgramBehaves (Strict.semantics (Open.change W) H p) (.Terminates tr n)) :
    ∃ pcs, Answers (.writes W) (Image.parts ⟨name,p,exe⟩) depth pcs tr n := checkImageServed_terminates hc hb

end LCC.Binary.Calls
