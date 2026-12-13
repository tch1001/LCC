/-
  Csharpminor to Cminor on a selected machine. Retain the existing stack
  layout and switch lowering. Check the stack limit at the selected width
  before reusing the common 64-bit fields for stack addresses.
-/
import LCC.Target.CminorBuiltins
import LCC.Cfrontend.Cminorgenproof

namespace LCC.Target.Cminorgen

open LCC.Cminorgen

def limit (t : Target) : Int := 2 ^ t.pointerBits - 1

theorem limit_le (t : Target) : limit t ≤ POfs.max_unsigned := by
  unfold limit pointerBits
  cases t.ptr64 <;> decide

def translFunction (t : Target) (f : Csharpminor.Function) : Res LCC.Cminor.Function :=
  let (env, sz) := build_compilenv f
  if sz ≤ limit t then transl_funbody env sz f
  else .error (msg "Cminorgen: too many local variables, stack size exceeded")

def translFundef (t : Target) (fd : Csharpminor.fundef) : Res LCC.Cminor.fundef :=
  transf_partial_fundef (translFunction t) fd

def translProgram (t : Target) (p : Csharpminor.program) : Res LCC.Cminor.program :=
  transform_partial_program (translFundef t) p

theorem translFunction_built (f : Csharpminor.Function) :
    translFunction built f = transl_function f := rfl

theorem translProgram_built (p : Csharpminor.program) :
    translProgram built p = transl_program p := rfl

theorem translFunction_iff (t : Target) (f : Csharpminor.Function) (tf : LCC.Cminor.Function) :
    translFunction t f = .ok tf ↔
      (build_compilenv f).2 ≤ limit t ∧ transl_function f = .ok tf := by
  unfold translFunction transl_function
  cases build_compilenv f with
  | mk env sz =>
    by_cases h : sz ≤ limit t
    · simp [h, Int.le_trans h (limit_le t)]
    · simp [h]

theorem symbols_preserved {t : Target} {p : Csharpminor.program} {q : LCC.Cminor.program}
    (h : translProgram t p = .ok q) (id : Ident) :
    Genv.find_symbol (Genv.globalenv q) id = Genv.find_symbol (Genv.globalenv p) id :=
  Genv.find_symbol_transf_partial (translFundef t)
    (match_transform_partial_program (translFundef t) p q h) id

/-- The original safe alignment suffices for every target's chunk alignment,
    including 64-bit loads with different alignment requirements. -/
theorem min_alignment (t : Target) (c : MemoryChunk) (sz : Int)
    (h : size_chunk c ≤ sz) : t.align_chunk c ∣ min_safe_alignment sz := by
  refine Int.dvd_trans (t.align_chunk_size c).2 ?_
  cases c <;> simp only [size_chunk] at h ⊢ <;> unfold min_safe_alignment <;>
    repeat' split
  all_goals first | omega | decide

def Bounded (state : compilenv × Int) : Prop :=
  0 ≤ state.2 ∧ ∀ id ofs, PTree.get id state.1 = some ofs → 0 ≤ ofs ∧ ofs ≤ state.2

theorem assign_bounded {state : compilenv × Int} (h : Bounded state) (item : Ident × Int) :
    Bounded (assign_variable state item) := by
  obtain ⟨env,sz⟩ := state
  obtain ⟨id,n⟩ := item
  simp only [Bounded, assign_variable] at h ⊢
  have hl := align_le sz (min_safe_alignment n) (min_safe_alignment_pos n)
  constructor
  · omega
  · intro i ofs hi
    rw [PTree.gsspec] at hi
    split at hi
    · cases hi; omega
    · have := h.2 i ofs hi
      omega

theorem build_bounded (f : Csharpminor.Function) : Bounded (build_compilenv f) := by
  have splitVars (xs : List (Ident × Int)) (s : compilenv × Int) (hs : Bounded s) :
      Bounded (assign_variables s xs) := by
    induction xs generalizing s with
    | nil => exact hs
    | cons x xs ih => exact ih _ (assign_bounded hs x)
  exact splitVars _ _ (by simp [Bounded])

/-- Every in-range mathematical offset has a machine representation that
    the shared Cminor evaluator accepts and recovers exactly. -/
theorem repr_exact {t : Target} {ofs : Int} (lo : 0 ≤ ofs) (hi : ofs ≤ limit t) :
    ∃ d : t.Ptrofs, Cminor.offset? t (POfs.repr ofs) = some d ∧ (d.toNat : Int) = ofs := by
  have h64 := I64.unsigned_repr ofs lo (Int.le_trans hi (limit_le t))
  change ((POfs.repr ofs).toNat : Int) = ofs at h64
  have hn : ofs.toNat < 2 ^ t.pointerBits := by
    unfold limit at hi
    have h : (ofs.toNat : Int) < 2 ^ t.pointerBits := by omega
    exact_mod_cast h
  let d := BitVec.ofNat t.pointerBits ofs.toNat
  have hd : d.toNat = ofs.toNat := by simp only [d, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have he : d.setWidth 64 = POfs.repr ofs := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hd]
    have h : ofs.toNat = (POfs.repr ofs).toNat := by omega
    rw [h, Nat.mod_eq_of_lt (POfs.repr ofs).isLt]
  refine ⟨d, ?_, by omega⟩
  rw [← he]
  exact Cminor.offset_exact _ _

theorem local_offset {t : Target} {f : Csharpminor.Function} {tf : LCC.Cminor.Function}
    {id : Ident} {ofs : Int} (h : translFunction t f = .ok tf)
    (hl : PTree.get id (build_compilenv f).1 = some ofs) :
    ∃ d : t.Ptrofs, Cminor.offset? t (POfs.repr ofs) = some d ∧ (d.toNat : Int) = ofs := by
  obtain ⟨lo, hi⟩ := (build_bounded f).2 id ofs hl
  exact repr_exact lo (Int.le_trans hi ((translFunction_iff ..).mp h).1)

/-- This is a simulation at the deployed target. The cross-target results
    above are about layout and representation, not full lowering. -/
theorem translProgram_correct [ExternalCalls] {p : Csharpminor.program} {q : LCC.Cminor.program}
    (h : translProgram built p = .ok q) :
    Smallstep.ForwardSimulation (Csharpminor.semantics p)
      (Cminor.standardSemantics built Cminor.effectsBuilt q) := by
  rw [Cminor.standardSemantics_built]
  exact Cminorgenproof.transl_program_correct p q (Cminorgenproof.transf_program_match h)

theorem translFunction_layout {t : Target} {f : Csharpminor.Function}
    {tf : LCC.Cminor.Function} (h : translFunction t f = .ok tf) :
    tf.fn_stackspace = (build_compilenv f).2 ∧ tf.fn_sig = f.fn_sig ∧
    0 ≤ tf.fn_stackspace ∧ tf.fn_stackspace ≤ limit t := by
  have hlo := (build_bounded f).1
  have hhi := ((translFunction_iff ..).mp h).1
  simp only [translFunction, if_pos hhi, transl_funbody] at h
  obtain ⟨body, _, he⟩ := Res.bind_inversion h
  cases he
  exact ⟨rfl, rfl, hlo, hhi⟩

theorem eval_local {t : Target} {f : Csharpminor.Function} {tf : LCC.Cminor.Function}
    {id : Ident} {ofs : Int} (h : translFunction t f = .ok tf)
    (hl : PTree.get id (build_compilenv f).1 = some ofs)
    (sp : Block) (symbols : Ident → Option Block) (vars : Ident → Option (Value t))
    (m : Memory t) :
    ∃ d : t.Ptrofs, (d.toNat : Int) = ofs ∧
      Cminor.eval symbols (.ptr sp 0) vars m (var_addr (build_compilenv f).1 id) =
        some (.ptr sp d) := by
  obtain ⟨d, hd, he⟩ := local_offset h hl
  exact ⟨d, he, by simp [var_addr, hl, Cminor.eval, Cminor.eval_constant, hd, Value.offset_ptr]⟩

/-- A declared local with an aligned in-bounds subaccess remains accessible
    in the packed frame, at its exact offset and with full permissions. -/
theorem local_access {t : Target} {f : Csharpminor.Function} {tf : LCC.Cminor.Function}
    {id : Ident} {sz : Int} {m m' : Mem} {sp : Block}
    (h : translFunction t f = .ok tf)
    (hn : ListNorepet (f.fn_vars.map Prod.fst)) (hl : (id, sz) ∈ f.fn_vars)
    (ha : Mem.alloc m 0 tf.fn_stackspace = (m', sp)) (c : MemoryChunk) (k : Int)
    (hk : 0 ≤ k ∧ k + size_chunk c ≤ sz) (hal : t.align_chunk c ∣ k) :
    ∃ ofs, PTree.get id (build_compilenv f).1 = some ofs ∧
      Memory.valid_access (t := t) ⟨m'⟩ c sp (ofs + k) .Freeable := by
  have hb := Cminorgenproof.build_compilenv_sound (fn := f) (cenv := (build_compilenv f).1)
    (sz := (build_compilenv f).2) rfl hn
  obtain ⟨ofs, hg, hd, lo, hi⟩ := hb.1 id sz hl
  refine ⟨ofs, hg, Int.dvd_add (Int.dvd_trans (min_alignment t c sz (by omega)) hd) hal, ?_⟩
  intro pos hp
  have he := (translFunction_layout h).1
  exact Mem.perm_alloc_2 _ _ _ _ _ ha _ _ (by omega)

theorem locals_separated {f : Csharpminor.Function}
    (hn : ListNorepet (f.fn_vars.map Prod.fst)) :
    Cminorgenproof.cenv_separated (build_compilenv f).1 f.fn_vars :=
  (Cminorgenproof.build_compilenv_sound (sz := (build_compilenv f).2) rfl hn).2

/-- Lower, initialize and run a Csharpminor program, with the same target
    used for the frame check, global data and Cminor execution. -/
def execute (t : Target) (p : Csharpminor.program) (input : Cminor.VolatileInput)
    (fuel : Nat) : Res (Option (Trace × Int32 × Mem)) := do
  let q ← translProgram t p
  return Cminor.executeStandard t q input fuel

theorem execute_sound {t : Target} {p : Csharpminor.program} {input : Cminor.VolatileInput}
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem} (other : LCC.Cminor.genv → Cminor.Effects)
    (h : execute t p input fuel = .ok (some (tr,n,m))) :
    ∃ q, translProgram t p = .ok q ∧
      ProgramBehaves (Cminor.standardSemantics t other q) (.Terminates tr n) := by
  obtain ⟨q,hq,he⟩ := Res.bind_inversion h
  exact ⟨q,hq,Cminor.executeStandard_sound other (Res.ok.inj he)⟩

theorem sig_preserved {t : Target} {fd : Csharpminor.fundef} {tf : LCC.Cminor.fundef}
    (h : translFundef t fd = .ok tf) : t.cminorSig tf = t.csharpminorSig fd := by
  cases fd with
  | External ef => cases h; rfl
  | Internal f =>
    simp only [translFundef, transf_partial_fundef] at h
    obtain ⟨g, hg, he⟩ := Res.bind_inversion h
    cases he
    exact (translFunction_layout hg).2.1

end LCC.Target.Cminorgen
