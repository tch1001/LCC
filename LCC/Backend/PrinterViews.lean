/-
  The printer emits zero lines for Pmovls_rr. Keep that operation separate
  from instructions recoverable from text. Record only the positions and
  register numbers of the erased views, and justify their erasure by the
  actual printer actions. The strict checker is unchanged.
-/
import LCC.Backend.PrintAsmProof

namespace LCC.PrintAsmProof.Views

open Asm PrintAsmaux

/-- A register number is recorded only for an erased low-word view. -/
def view : Instruction → Option Ireg
  | .Pmovls_rr r => some r
  | _ => none

private theorem view_some {i : Instruction} {r : Ireg} (h : view i = some r) :
    i = .Pmovls_rr r := by
  unfold view at h
  split at h
  · cases h
    rfl
  · contradiction

def eraseCode (c : Asm.code) : Asm.code := c.filter fun i => (view i).isNone

def eraseFunction (f : Asm.Function) : Asm.Function :=
  { f with fn_code := eraseCode f.fn_code }

def erase (p : Asm.program) : Asm.program :=
  transform_program (transf_fundef eraseFunction) p

private def emitAll (c : Asm.code) : PM PUnit :=
  forIn c PUnit.unit fun i _ => do
    TargetPrinter.print_instruction i
    pure (.yield PUnit.unit)

private theorem emitAll_cons (i : Instruction) (c : Asm.code) :
    emitAll (i :: c) = (TargetPrinter.print_instruction i >>= fun _ => emitAll c) := by
  unfold emitAll
  rw [List.forIn_cons, bind_assoc]
  simp

private theorem emitAll_erase (c : Asm.code) : emitAll (eraseCode c) = emitAll c := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    cases h : view i with
    | none =>
      have he : eraseCode (i :: c) = i :: eraseCode c := by simp [eraseCode, h]
      rw [he, emitAll_cons, emitAll_cons i c, ih]
    | some r =>
      have he : eraseCode (i :: c) = eraseCode c := by simp [eraseCode, h]
      rw [he, ih, emitAll_cons, view_some h]
      rfl

theorem print_instructions_erase (f : Asm.Function) :
    TargetPrinter.print_instructions (eraseFunction f) = TargetPrinter.print_instructions f := by
  have h := emitAll_erase f.fn_code
  unfold emitAll at h
  simp only [TargetPrinter.print_instructions, eraseFunction, h]

/-- Unconditional, byte-for-byte equality of the real printer's results.
    No change to the configuration, fresh labels, literals or comments. -/
theorem render_erase (cfg : Config) (p : Asm.program) :
    PrintAsm.renderProgram cfg (erase p) = PrintAsm.renderProgram cfg p :=
  PrintAsm.renderProgram_congr cfg p eraseFunction print_instructions_erase

/-- Pointwise hardware interpretation of a typed integer register. -/
def Holds (bits : Int64) : Val → Prop
  | .Vlong n => bits = n
  | .Vint n => I64.loword bits = n
  | _ => False

/-- A typed narrowing step changes the Asm view of a register while the
    same physical bits still represent the result. Memory and all other
    integer registers stay unchanged. The abstract PC advances normally. -/
theorem lowword_step (ge : Asm.genv) (f : Asm.Function) (rs : regset) (m : Mem)
    (r : Ireg) (n : Int64) (hr : rs (.IR r) = .Vlong n) :
    ∃ rs', exec_instr ge f (.Pmovls_rr r) rs m = .Next rs' m ∧
      Holds n (rs' (.IR r)) ∧ rs' .PC = Val.offset_ptr (rs .PC) POfs.one ∧
      ∀ q : Ireg, q ≠ r → rs' (.IR q) = rs (.IR q) := by
  refine ⟨nextinstr (Pregmap.set (.IR r) (Val.loword (rs (.IR r))) rs), rfl, ?_, rfl, ?_⟩
  · change Holds n (if (Preg.IR r) = .IR r then Val.loword (rs (.IR r)) else rs (.IR r))
    simp [hr, Val.loword, Holds]
  · intro q hq
    change (if (Preg.IR q) = .IR r then Val.loword (rs (.IR r)) else rs (.IR q)) = _
    simp [hq]

/-- A ghost position map. None consumes one genuine decoded instruction.
    Some r inserts the zero-line narrowing view of r at this exact position. -/
abbrev Layout := List (Option Ireg)

def restoreCode : Layout → Asm.code → Option Asm.code
  | [], [] => some []
  | some r :: xs, c => (Instruction.Pmovls_rr r :: ·) <$> restoreCode xs c
  | none :: xs, i :: c => (i :: ·) <$> restoreCode xs c
  | _, _ => none

theorem restoreCode_erase (c : Asm.code) :
    restoreCode (c.map view) (eraseCode c) = some c := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    cases h : view i with
    | some r =>
      have he : eraseCode (i :: c) = eraseCode c := by simp [eraseCode, h]
      rw [he, List.map_cons, h, restoreCode, ih, view_some h]
      rfl
    | none =>
      have he : eraseCode (i :: c) = i :: eraseCode c := by simp [eraseCode, h]
      rw [he, List.map_cons, h, restoreCode, ih]
      rfl

private abbrev Global := Ident × Globdef Asm.fundef Unit

private def layout : Global → Layout
  | (_, .Gfun (.Internal f)) => f.fn_code.map view
  | _ => []

private def restoreDecl : Layout → Global → Option Global
  | xs, (id, .Gfun (.Internal f)) => do
    let c ← restoreCode xs f.fn_code
    return (id, .Gfun (.Internal { f with fn_code := c }))
  | [], d => some d
  | _, _ => none

private def restoreDecls : List Layout → List Global → Option (List Global)
  | [], [] => some []
  | xs :: rest, d :: ds => do
    return (← restoreDecl xs d) :: (← restoreDecls rest ds)
  | _, _ => none

private theorem restoreDecl_erase (d : Global) :
    restoreDecl (layout d) (transform_program_globdef (transf_fundef eraseFunction) d) = some d := by
  rcases d with ⟨id, (fd | v)⟩
  · cases fd with
    | External => rfl
    | Internal f =>
      simp [restoreDecl, layout, transform_program_globdef, transf_fundef, eraseFunction,
        restoreCode_erase]
  · rfl

private theorem restoreDecls_erase (ds : List Global) :
    restoreDecls (ds.map layout)
      (ds.map (transform_program_globdef (transf_fundef eraseFunction))) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [restoreDecls, restoreDecl_erase, ih]

structure Metadata where
  visible : Guide
  views : List Layout

def metadata (p : Asm.program) : Metadata :=
  ⟨guide (erase p), p.prog_defs.map layout⟩

/-- Parse all visible instructions and data first, then restore just the
    omitted views. This requires more metadata than strict `decode`. -/
def recover (cfg : Config) (md : Metadata) (s : String) : Option Asm.program := do
  let p ← decode cfg md.visible s
  let defs ← restoreDecls md.views p.prog_defs
  return { p with prog_defs := defs }

/-- Validate the input program modulo exactly the operations for which
    `render_erase` proves the actual printer emits nothing. -/
def validate (cfg : Config) (p : Asm.program) (s : String) : Bool :=
  check cfg (erase p) s

theorem validate_sound {cfg : Config} {p : Asm.program} {s : String}
    (h : validate cfg p s = true) :
    decode cfg (guide (erase p)) s = some (erase p) ∧ recover cfg (metadata p) s = some p := by
  have hd := check_sound h
  refine ⟨hd, ?_⟩
  unfold recover metadata
  simp only [hd]
  simp [erase, transform_program, restoreDecls_erase]

def render (cfg : Config) (p : Asm.program) : Option String :=
  checkedRender cfg (erase p)

theorem render_sound {cfg : Config} {p : Asm.program} {s : String} (h : render cfg p = some s) :
    PrintAsm.renderProgram cfg p = s ∧ decode cfg (guide (erase p)) s = some (erase p) ∧
    recover cfg (metadata p) s = some p := by
  obtain ⟨ho, hd⟩ := (checkedRender_iff cfg (erase p) s).mp h
  rw [render_erase] at ho
  exact ⟨ho, validate_sound ((check_iff ..).mpr hd)⟩


/-- Count visible instructions strictly before a source position. -/
def visibleIndex (c : Asm.code) (n : Nat) := (eraseCode (c.take n)).length

theorem visible_fetch {c : Asm.code} {n : Nat} {i : Instruction}
    (hi : c[n]? = some i) (hv : view i = none) :
    (eraseCode c)[visibleIndex c n]? = some i := by
  induction c generalizing n with
  | nil => simp at hi
  | cons j c ih =>
    cases n with
    | zero =>
      simp at hi
      subst j
      simp [visibleIndex, eraseCode, hv]
    | succ n =>
      have h := ih (n := n) (by simpa using hi)
      cases hj : view j <;> simpa [visibleIndex, eraseCode, hj] using h

/-- Every visible instruction of the original expanded program has a
    nonempty, contiguous textual occurrence, even if the same function
    contains unprinted low-word views. -/
theorem printed_visible_fetch {cfg : Config} {p : Asm.program} {s : String}
    (h : render cfg p = some s) {id : Ident} {f : Asm.Function}
    (hd : (id, .Gfun (.Internal f)) ∈ p.prog_defs) {n : Nat} {i : Instruction}
    (hi : Asm.find_instr (Int.ofNat n) f.fn_code = some i) (hv : view i = none) :
    Occurs cfg (guide (erase p)) (PrintAsm.renderProgram cfg p) id
      (eraseCode f.fn_code) (visibleIndex f.fn_code n) i := by
  have hm : (id, .Gfun (.Internal (eraseFunction f))) ∈ (erase p).prog_defs :=
    List.mem_map.mpr ⟨_, hd, rfl⟩
  have hf : Asm.find_instr (Int.ofNat (visibleIndex f.fn_code n))
      (eraseFunction f).fn_code = some i := by
    rw [find_instr_nat]
    rw [find_instr_nat] at hi
    exact visible_fetch hi hv
  rw [← render_erase cfg p]
  exact printed_fetch h hm hf

theorem printed_object {cfg : Config} {p : Asm.program} {s : String}
    (h : render cfg p = some s) {id : Ident} {v : Globvar Unit}
    (hd : (id, .Gvar v) ∈ p.prog_defs) (hne : v.gvar_init ≠ []) :
    ELF.ObjectAt cfg (ELF.symbols cfg (guide (erase p)))
      ((PrintAsm.renderProgram cfg p).splitOn "\n") id v.gvar_init := by
  have hm : (id, .Gvar v) ∈ (erase p).prog_defs := List.mem_map.mpr ⟨_, hd, rfl⟩
  rw [← render_erase cfg p]
  exact PrintAsmProof.printed_object h hm hne

end LCC.PrintAsmProof.Views
