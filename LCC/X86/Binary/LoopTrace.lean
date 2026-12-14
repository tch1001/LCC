/-
  Execute the expanded Asm machine and project its actual instruction
  indices through checked ELF instruction sites. A trace is complete only
  when the machine returns with a balanced stack and an integer result.
-/
import LCC.X86.Binary.LoopLayout
import LCC.X86.AsmexpandProof.Behavior

namespace LCC.Binary.LoopTrace

open Asm

def emit (row : Row) (pcs : List Nat) : List Nat :=
  if row.width = 0 then pcs else row.pc :: pcs

/-- One Asm step either contributes its relative byte PC or consumes a
    label/CFI directive. The layout, fetch and execution refer to the
    same instruction, including every iteration of a backward branch. -/
inductive Path (u : Input) (s : Location) (b : LCC.Block) (f : Asm.Function)
    (rows : List Row) : Asm.State → List Nat → Int32 → Prop
  | done {st n} (exit : AsmexpandProof.exitResult st = some n) : Path u s b f rows st [] n
  | step {rs m o row i left right frag next pcs n}
      (pc : rs (.PC) = Val.Vptr b o)
      (offset : rows[o.toNat]? = some row)
      (code : f.fn_code = left ++ i :: right)
      (index : left.length = o.toNat)
      (fetch : find_instr (POfs.unsigned o) f.fn_code = some i)
      (site : Site u s left i row.pc frag)
      (width : frag.exe.length = row.width)
      (zero : row.width = 0 ↔ directive i = true)
      (exec : (AsmexpandProof.semantics u.program).Step (.State rs m) E0 next)
      (tail : Path u s b f rows next pcs n) :
      Path u s b f rows (.State rs m) (emit row pcs) n

/-- A symbol in both files, its unique global-environment address, the
    checked static layout, and a full dynamic execution from startup. -/
def Observed (u : Input) (s : Location) (pcs : List Nat) (n : Int32) : Prop :=
  Located u u.program.prog_main s ∧
  ∃ b f rows st,
    Genv.find_symbol (Genv.globalenv u.program) u.program.prog_main = some b ∧
    Genv.find_funct_ptr (Genv.globalenv u.program) b = some (.Internal f) ∧
    Layout u s f.fn_code rows ∧ AsmexpandProof.start u.program = some st ∧
    Path u s b f rows st pcs n

theorem Path.terminates {u s b f rows st pcs n} (h : Path u s b f rows st pcs n) :
    ∃ sf, (AsmexpandProof.semantics u.program).Star st E0 sf ∧
      AsmexpandProof.exitResult sf = some n := by
  induction h with
  | done he => exact ⟨_,.refl _,he⟩
  | step _ _ _ _ _ _ _ _ hex _ ih =>
    obtain ⟨sf,hs,hf⟩ := ih
    exact ⟨sf,.step hex hs rfl,hf⟩

theorem Observed.terminates {u s pcs n} (h : Observed u s pcs n) :
    ProgramBehaves (AsmexpandProof.semantics u.program) (.Terminates E0 n) := by
  obtain ⟨_,_,_,_,st,_,_,_,hi,hp⟩ := h
  obtain ⟨sf,hs,hf⟩ := hp.terminates
  exact .program_runs st _ (by exact hi) (.state_terminates _ sf _ hs hf)

theorem Observed.result {u s pcs n r} (h : Observed u s pcs n)
    (hq : ∀ b, ProgramBehaves (AsmexpandProof.semantics u.program) b ↔
      b = .Terminates E0 r) : n = r :=
  (ProgramBehavior.Terminates.inj ((hq _).mp h.terminates)).2

/-- Each listed address identifies a nonempty instruction fully inside the
    loaded main symbol. The bytes and offsets are from the two files. -/
theorem Path.sites {u s b f rows st pcs n p} (h : Path u s b f rows st pcs n)
    (hp : p ∈ pcs) : ∃ left i right frag,
      f.fn_code = left ++ i :: right ∧ Site u s left i p frag ∧
      0 < frag.exe.length ∧ directive i = false := by
  induction h with
  | done => contradiction
  | @step rs m o row i left right frag next pcs n pc off code idx fetch site width hz ex tail ih =>
    unfold emit at hp
    split at hp
    · exact ih hp
    next hn =>
      rcases List.mem_cons.mp hp with rfl | h
      · exact ⟨left,i,right,frag,code,site,by omega,
          Bool.eq_false_iff.mpr (fun hi => hn (hz.mpr hi))⟩
      · exact ih h

/-- Fetching outside the main block fails even when the destination is a
    different, valid internal function. This checker handles a single body. -/
def stepAt (p : Asm.program) (b : LCC.Block) (rows : List Row) :
    Asm.State → Option (Row × Asm.State)
  | st@(.State rs _) => do
    let .Vptr block o := rs .PC | none
    if block = b then
      let row ← rows[o.toNat]?
      let next ← AsmexpandProof.tick AsmexpandProof.exec (Genv.globalenv p) st
      return (row,next)
    else none

def run (p : Asm.program) (b : LCC.Block) (rows : List Row) :
    Nat → Asm.State → Option (List Nat × Int32)
  | 0, st => (AsmexpandProof.exitResult st).map (fun n => ([],n))
  | k+1, st =>
    match AsmexpandProof.exitResult st with
    | some n => some ([],n)
    | none => do
      let (row,next) ← stepAt p b rows st
      let (pcs,n) ← run p b rows k next
      return (emit row pcs,n)

private theorem step_sound {u s b f rows st next row pcs n}
    (layout : Layout u s f.fn_code rows)
    (h : stepAt u.program b rows st = some (row,next))
    (ht : Path u s b f rows next pcs n) :
    Path u s b f rows st (emit row pcs) n := by
  cases st with
  | State rs m =>
    simp only [stepAt] at h
    split at h <;> try contradiction
    rename_i blk o hp
    split at h <;> try contradiction
    subst blk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_,hr,_,hn,rfl,rfl⟩ := h
    obtain ⟨left,i,right,frag,hc,hi,hf,hs,hw,hz⟩ := layout.site hr
    exact .step hp hr hc hi hf hs hw hz ⟨rfl,hn⟩ ht

theorem run_sound {u s b f rows st pcs n fuel} (layout : Layout u s f.fn_code rows)
    (h : run u.program b rows fuel st = some (pcs,n)) :
    Path u s b f rows st pcs n ∧ pcs.length ≤ fuel := by
  induction fuel generalizing st pcs with
  | zero =>
    simp only [run, Option.map_eq_some_iff] at h
    obtain ⟨_,he,hp⟩ := h
    cases hp
    exact ⟨.done he,Nat.le_refl _⟩
  | succ k ih =>
    rw [run] at h
    split at h
    · cases h
      exact ⟨.done (by assumption),Nat.zero_le _⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨row,next⟩,hn,⟨tail,r⟩,hr,he⟩ := h
      cases he
      obtain ⟨hp,hlen⟩ := ih hr
      refine ⟨step_sound layout hn hp,?_⟩
      unfold emit
      split <;> simp only [List.length_cons] <;> omega

def observe (fuel : Nat) (u : Input) : Option (List Nat × Int32) := do
  let s ← locate u u.program.prog_main
  let b ← Genv.find_symbol (Genv.globalenv u.program) u.program.prog_main
  let .Internal f ← Genv.find_funct_ptr (Genv.globalenv u.program) b | none
  let rows ← index u s.val f.fn_code
  let st ← AsmexpandProof.start u.program
  run u.program b rows.val fuel st

theorem observe_sound {fuel u pcs n} (h : observe fuel u = some (pcs,n)) :
    (∃ s, Observed u s pcs n) ∧ pcs.length ≤ fuel := by
  simp only [observe, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s,_,b,hb,fd,hf,hr⟩ := h
  cases fd with
  | External => contradiction
  | Internal f =>
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨rows,_,st,hi,hr⟩ := hr
    obtain ⟨hp,hl⟩ := run_sound (f := f) rows.property hr
    exact ⟨⟨s.val,s.property,b,f,rows.val,st,hb,hf,rows.property,hi,hp⟩,hl⟩

end LCC.Binary.LoopTrace
