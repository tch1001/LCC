/-
  From a raw source text with `malloc` to the bytes of a linked image. In
  the source `malloc` always succeeds. In the machine it is a function of
  the environment that can return a null pointer, and then nothing more is
  claimed (`Starved`, inside `Answers`).

  CompCert's `free` accepts some addresses that are not the start of a block,
  a real `free` does not. The compiler's correctness does not say that the
  code calls it with the right ones, so this is a case of the theorem,
  excluded if the unit does not import `free` or by one run of the Asm.
-/
import LCC.Driver.Integration.HeapText

namespace LCC.Integration.Source

open Cparser
open CSemantics.Objects (Library Model)
open Cfrontend.C2CProof.Objects (Honest Plain)
open AsmexpandProof (Raw.Step Raw.Marks start)
open AsmexpandProof.Open (meaning)
open AsmexpandProof.Heap (Misused Overflows terminates_raw star_raw served served_iff)
open AsmexpandProof.Static (marks)
open Binary.Calls (Image Image.parts Answers checkImageRaw checkImageRaw_answers checkImageRawWith
  checkImageRawWith_terminates)
open Binary.Calls.External (Reached survey survey_sound)

variable {L : Library} {opts : Pipeline.Options} {env : Preprocess.Env}
  {name source candidate : String} {exe : ByteArray} {i : Image} {t : Trace} {r : Int32}
  {p' : Asm.program} {temps : Bool}

/-- The program does not import `free`. -/
def freeless (p : Asm.program) : Bool :=
  p.prog_defs.all fun | (_, .Gfun (.External .EF_free)) => false | _ => true

theorem freeless_uses {p : Asm.program} (h : freeless p = true) (s : Asm.State) : ¬ Misused (Genv.globalenv p) s := by
  cases s with
  | State rs m =>
  rintro ⟨here, _⟩
  obtain ⟨_, b, _, hb⟩ := served_iff.mp here
  obtain ⟨id, hm⟩ := Genv.find_funct_ptr_inversion p hb
  exact absurd (List.all_eq_true.mp h _ hm) (by simp)

def misused (ge : Asm.genv) : Asm.State → Bool
  | .State rs m => match served ge rs with
    | some .EF_free => (AsmexpandProof.Open.release [rs (.IR .RDI)] m).isNone
    | _ => false

theorem misused_iff {ge : Asm.genv} {s : Asm.State} : misused ge s = true ↔ Misused ge s := by
  cases s with
  | State rs m =>
  simp only [misused, Misused]
  split
  · next h => simp [h]
  · next h => exact ⟨nofun, fun e => absurd e.1 h⟩

/-- A function starts for which the stack does not suffice. -/
def exhausted (q : Asm.program) : Asm.State → Bool
  | .State rs _ => match rs .PC with
    | .Vptr fb o => o == POfs.zero && match Genv.find_funct_ptr (Genv.globalenv q) fb with
      | some (.Internal f) => match f.fn_code, rs (.IR .RSP) with
        | .Psubq_ri .RSP n :: _, .Vptr _ o => decide (POfs.unsigned o < I64.unsigned n + 16)
        | _, _ => false
      | _ => false
    | _ => false

theorem exhausted_of {q : Asm.program} {s : Asm.State} (h : AsmexpandProof.Open.Exhausted q s) :
    exhausted q s = true := by
  cases s with
  | State rs m =>
  obtain ⟨fb, f, n, k, stk, o, pc, fn, code, sp, full⟩ := h
  simp [exhausted, pc, fn, code, sp, full]

/-- States that one run of the expanded Asm must not reach. -/
def lost (q : Asm.program) (s : Asm.State) : Bool := misused (Genv.globalenv q) s || exhausted q s

/-- As `translateCodeImageRaw`, for units that call `malloc`. The second part
    of the result is the program before the expansion. -/
def translateHeapImage (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (exe : ByteArray) (temps : Bool := false) : Option (Image × Asm.program) := do
  let (c, p', q, _) ← translateHeapCode opts env name source candidate temps
  let names := Binary.names (withImports c.tr (importsOf c.tr)).c2cState.atoms
  if checkImageRaw (marks p') names q exe then return (⟨names, q, exe⟩, p') else none

/-- **From raw text with `malloc` to machine code, for every library.** The
    machine code has the events and the result of the text, or the expanded
    Asm in it needs more stack than `stackDepth`, or it calls `free` with an
    address that is not the start of a block. -/
theorem translateHeapImage_correct
    (h : translateHeapImage opts env name source candidate exe temps = some (i, p'))
    (hL : Honest L) (hP : Plain L.model)
    (run : Returns (linked (Cparser.CSemantics.Objects.heap L.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ((∃ pcs, Answers (meaning L) i.parts stackDepth pcs t r) ∨
      (∃ t₁ t₂, t = t₁ ++ t₂ ∧ Overflows (meaning L) (marks p') i.program t₁) ∨
      ∃ s, Reached (meaning L) i.program s (marks p') ∧ Misused (Genv.globalenv i.program) s) := by
  simp only [translateHeapImage, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  refine ⟨rfl, ?_⟩
  rcases (translateHeapCode_correct h hL hP run).1 with only | over
  · rcases terminates_raw ((only _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
    · exact .inl (checkImageRaw_answers ok runs (Binary.Calls.External.Enough.full _ _ _))
    · exact .inr (.inr ⟨u, ⟨s, t', start, star⟩, bad⟩)
  · exact .inr (.inl over)

/-- Without the other two cases: the stack has a static bound, and the unit
    does not import `free`. -/
def translateHeapImageStatic (opts : Pipeline.Options) (env : Preprocess.Env) (name source candidate : String)
    (exe : ByteArray) (temps : Bool := false) : Option Image := do
  let (c, p', q, _) ← translateHeap opts env name source candidate temps
  let names := Binary.names (withImports c.tr (importsOf c.tr)).c2cState.atoms
  if checkImageRaw (marks p') names q exe && freeless q then return ⟨names, q, exe⟩ else none

/-- **The machine code has the events and the result of the text**, for units
    that call `malloc` and not `free`. -/
theorem translateHeapImageStatic_correct
    (h : translateHeapImageStatic opts env name source candidate exe temps = some i)
    (hL : Honest L) (hP : Plain L.model)
    (run : Returns (linked (Cparser.CSemantics.Objects.heap L.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (meaning L) i.parts stackDepth pcs t r := by
  simp only [translateHeapImageStatic, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, checked⟩ := h
  split at checked <;> cases checked
  rename_i ok
  obtain ⟨ok, no⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨rfl, ?_⟩
  rcases terminates_raw (((translateHeap_correct h hL hP run).1 _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
  · exact checkImageRaw_answers ok runs (Binary.Calls.External.Enough.full _ _ _)
  · exact absurd bad (freeless_uses no u)

/-- As `translateImageWith`, for units that call `malloc` and `free`. One run
    with the library `L` shows that accesses through pointers stay in the
    data of their function, that `free` gets the start of a block and that
    the stack suffices. -/
def translateHeapImageWith (L : Library) (opts : Pipeline.Options) (env : Preprocess.Env)
    (name source candidate : String) (exe : ByteArray) (fuel : Nat) (temps : Bool := false) :
    Option (Image × Nat) := do
  let (c, p', q, _) ← translateHeapCode opts env name source candidate temps
  let names := Binary.names (withImports c.tr (importsOf c.tr)).c2cState.atoms
  let depth ← checkImageRawWith (meaning L) (marks p') names q exe fuel
  let _ ← survey (fun s => !lost q s) (meaning L) q fuel (marks p')
  return (⟨names, q, exe⟩, depth)

/-- **One run:** the machine code has the events and the result of the text.
    `h` speaks about the library `L` only. -/
theorem translateHeapImageWith_correct {fuel depth : Nat}
    (h : translateHeapImageWith L opts env name source candidate exe fuel temps = some (i, depth))
    (hL : Honest L) (hP : Plain L.model)
    (run : Returns (linked (Cparser.CSemantics.Objects.heap L.model) temps) env name source (r, t)) :
    i.exe = exe ∧ ∃ pcs, Answers (meaning L) i.parts depth pcs t r := by
  simp only [translateHeapImageWith, bind, pure, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, p', q', q, h, d, checked, d', good, eq⟩ := h
  cases eq
  refine ⟨rfl, ?_⟩
  have never : ∀ {s t' u}, start q' = some s →
      Smallstep.Star (Raw.Step (meaning L) (marks p')) (Genv.globalenv q') s t' u → lost q' u = false :=
    fun start star => by simpa using (survey_sound good).2 _ ⟨_, _, start, star⟩
  rcases (translateHeapCode_correct h hL hP run).1 with only | ⟨t₁, t₂, _, s, u, start, star, full⟩
  · rcases terminates_raw ((only _).mpr rfl) with runs | ⟨s, t', u, start, star, bad⟩
    · exact checkImageRawWith_terminates checked runs
    · simpa [lost, misused_iff.mpr bad] using never start star
  · rcases star_raw star with star | ⟨t', v, star, bad⟩
    · simpa [lost, exhausted_of full] using never start star
    · simpa [lost, misused_iff.mpr bad] using never start star

end LCC.Integration.Source
