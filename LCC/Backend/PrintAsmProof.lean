/-
  Checked x86-64 Linux assembly printing. The actual compiler and printer
  remain unchanged. Acceptance requires reconstructing the expanded program
  from GNU AT&T text and non-textual declaration and typing information.
-/
import LCC.Backend.ReadAsm
import LCC.Backend.PrintAsm
import LCC.X86.PrinterLabels

namespace LCC.PrintAsmProof

open PrintAsmaux (Config)

/- The AST has no global DecidableEq instance for programs. Use a private
   lossless product representation to avoid installing orphan instances. -/
private inductive Contents where
  | ext (ef : ExternalFunction)
  | body (sg : Signature) (code : Asm.code)
  | obj (ro vol : Bool) (data : List InitData)
  deriving DecidableEq

private abbrev Packed := List (Ident × Contents) × List Ident × Ident

private def packDecl (d : Ident × Globdef Asm.fundef Unit) : Ident × Contents :=
  (d.1, match d.2 with
    | .Gfun (.External ef) => .ext ef
    | .Gfun (.Internal f) => .body f.fn_sig f.fn_code
    | .Gvar v => .obj v.gvar_readonly v.gvar_volatile v.gvar_init)

private def unpackDecl (d : Ident × Contents) : Ident × Globdef Asm.fundef Unit :=
  (d.1, match d.2 with
    | .ext ef => .Gfun (.External ef)
    | .body sg code => .Gfun (.Internal ⟨sg, code⟩)
    | .obj ro vol data => .Gvar ⟨(), data, ro, vol⟩)

private def pack (p : Asm.program) : Packed :=
  (p.prog_defs.map packDecl, p.prog_public, p.prog_main)

private def unpack (p : Packed) : Asm.program :=
  ⟨p.1.map unpackDecl, p.2.1, p.2.2⟩

private theorem unpack_pack (p : Asm.program) : unpack (pack p) = p := by
  have h : unpackDecl ∘ packDecl = id := by
    funext d
    rcases d with ⟨id, (f | v)⟩
    · cases f <;> rfl
    · rfl
  simp [unpack, pack, List.map_map, h]

/-- Independently parse and compare the entire file. No call to the
    renderer is made during checking. -/
def check (cfg : Config) (p : Asm.program) (s : String) : Bool :=
  decide ((decode cfg (guide p) s).map pack = some (pack p))

theorem check_sound {cfg : Config} {p : Asm.program} {s : String}
    (h : check cfg p s = true) : decode cfg (guide p) s = some p := by
  unfold check at h
  have he := congrArg (Option.map unpack) (of_decide_eq_true h)
  cases hd : decode cfg (guide p) s <;> simp [hd, unpack_pack] at he ⊢
  exact he

theorem check_iff (cfg : Config) (p : Asm.program) (s : String) :
    check cfg p s = true ↔ decode cfg (guide p) s = some p := by
  refine ⟨check_sound, fun h => ?_⟩
  simp [check, h]

/-- Fail-closed version of the real non-debug printer, for use by callers
    prepared to handle an unsupported program. -/
def checkedRender (cfg : Config) (p : Asm.program) : Option String :=
  let s := PrintAsm.renderProgram cfg p
  if check cfg p s then some s else none

theorem checkedRender_iff (cfg : Config) (p : Asm.program) (s : String) :
    checkedRender cfg p = some s ↔
    PrintAsm.renderProgram cfg p = s ∧ decode cfg (guide p) s = some p := by
  unfold checkedRender
  dsimp only
  split
  · rename_i hc
    simp only [Option.some.injEq]
    exact ⟨fun he => ⟨he, he ▸ check_sound hc⟩, And.left⟩
  · rename_i hc
    simp only [reduceCtorEq, false_iff]
    rintro ⟨rfl, hd⟩
    exact hc ((check_iff ..).mpr hd)

/-- No two distinct accepted programs with the same erased metadata can
    give the same file. Omitting the metadata premise would be unsound:
    Pmovl_ri and some Pmovq_ri instructions have identical text. -/
theorem checked_injective {cfg : Config} {p q : Asm.program} {s : String}
    (hp : check cfg p s = true) (hq : check cfg q s = true)
    (hg : guide p = guide q) : p = q := by
  have h := check_sound hp
  rw [hg, check_sound hq] at h
  exact (Option.some.inj h).symm

/-- Interpret the accepted output under any semantics for expanded programs.
    This transports the given semantics; it does not identify it with a CPU
    or with an assembler implementation. -/
theorem checkedRender_roundtrip {α : Type u} (interpret : Asm.program → α)
    {cfg : Config} {p : Asm.program} {s : String} (h : checkedRender cfg p = some s) :
    (decode cfg (guide p) s).map interpret = some (interpret p) := by
  rw [((checkedRender_iff ..).mp h).2]
  rfl


/-- Relate Asm's instruction lookup to the index in the recovered body. -/
theorem find_instr_nat (n : Nat) (c : Asm.code) :
    Asm.find_instr (Int.ofNat n) c = c[n]? := by
  induction c generalizing n with
  | nil => simp [Asm.find_instr]
  | cons i c ih =>
    cases n with
    | zero => rfl
    | succ n => simp [Asm.find_instr, ← ih]; omega

/-- A concrete instruction group strictly inside the function's ELF
    framing directives. No overlap, extra lines or gaps are possible
    in this partition of the body. -/
def Occurs (cfg : Config) (g : Guide) (s : String) (id : Ident)
    (c : Asm.code) (n : Nat) (i : Asm.Instruction) : Prop :=
  ∃ (ctx : ATT.Context) (pre chunk post : List String),
    ctx.names = ELF.symbols cfg g ∧ ctx.plt = cfg.symbol_is_relocatable ∧
    ATT.Reads ctx pre (c.take n) ∧
    ATT.instruction ctx (ATT.hint i) chunk = some i ∧
    1 ≤ chunk.length ∧ chunk.length ≤ 4 ∧
    ATT.Reads ctx post (c.drop (n + 1)) ∧
    ELF.prologue cfg id ++ (pre ++ chunk ++ post) ++ ELF.epilogue cfg id <:+: s.splitOn "\n"

theorem check_fetch {cfg : Config} {p : Asm.program} {s : String}
    (h : check cfg p s = true) {id : Ident} {f : Asm.Function}
    (hd : (id, .Gfun (.Internal f)) ∈ p.prog_defs) {n : Nat} {i : Asm.Instruction}
    (hi : Asm.find_instr (Int.ofNat n) f.fn_code = some i) :
    Occurs cfg (guide p) s id f.fn_code n i := by
  obtain ⟨ctx, body, hn, hp, hr, hblock⟩ := ELF.decode_function (check_sound h) hd
  rw [find_instr_nat] at hi
  obtain ⟨pre, chunk, post, rfl, hl, hc, ht⟩ := hr.fetch hi
  have len := (ATT.instruction_shape hc).2
  refine ⟨ctx, pre, chunk, post, hn, hp, hl, hc, ?_, ?_, ht, hblock⟩
  all_goals rw [len]; cases ATT.hint i <;> simp [ATT.arity]

theorem printed_fetch {cfg : Config} {p : Asm.program} {s : String}
    (h : checkedRender cfg p = some s) {id : Ident} {f : Asm.Function}
    (hd : (id, .Gfun (.Internal f)) ∈ p.prog_defs) {n : Nat} {i : Asm.Instruction}
    (hi : Asm.find_instr (Int.ofNat n) f.fn_code = some i) :
    Occurs cfg (guide p) (PrintAsm.renderProgram cfg p) id f.fn_code n i := by
  obtain ⟨he, hp⟩ := (checkedRender_iff ..).mp h
  rw [he]
  exact check_fetch ((check_iff ..).mpr hp) hd hi

theorem printed_object {cfg : Config} {p : Asm.program} {s : String}
    (h : checkedRender cfg p = some s) {id : Ident} {v : Globvar Unit}
    (hd : (id, .Gvar v) ∈ p.prog_defs) (hne : v.gvar_init ≠ []) :
    ELF.ObjectAt cfg (ELF.symbols cfg (guide p))
      ((PrintAsm.renderProgram cfg p).splitOn "\n") id v.gvar_init := by
  obtain ⟨he, hp⟩ := (checkedRender_iff ..).mp h
  rw [he]
  exact ELF.decode_object hp hd hne

end LCC.PrintAsmProof
