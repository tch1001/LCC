/- Emit a complete GNU assembly unit, with ARM-specific initializers. -/
import LCC.ARM.TargetPrinter
import LCC.Common.Sections

namespace LCC.ARM.TargetPrinter

/-- What the source says about the placement of a definition. By default
    objects are aligned to 8 bytes in `.data` or `.rodata`. -/
structure Placement where
  align : Option Nat := none
  section_ : Option Sections.SectionName := none
  /-- An inline definition, for which another unit has the external one. -/
  skip : Bool := false
  /-- Objects without an initial value are common symbols. -/
  common : Bool := false

def sectionName : Sections.SectionName → String
  | .Section_text | .Section_literal _ | .Section_jumptable => line ".text" []
  | .Section_data .Uninit | .Section_small_data .Uninit => line ".bss" []
  | .Section_data _ | .Section_small_data _ => line ".data" []
  | .Section_const .Init_reloc | .Section_small_const .Init_reloc =>
      line ".section" [".data.rel.ro","\"aw\"","%progbits"]
  | .Section_const _ | .Section_small_const _ | .Section_string _ => line ".section" [".rodata"]
  | .Section_user s w x =>
      line ".section" [s!"\"{s}\"",s!"\"a{if w then "w" else ""}{if x then "x" else ""}\"","%progbits"]
  | .Section_debug_info _ => line ".section" [".debug_info","\"\"","%progbits"]
  | .Section_debug_loc => line ".section" [".debug_loc","\"\"","%progbits"]
  | .Section_debug_abbrev => line ".section" [".debug_abbrev","\"\"","%progbits"]
  | .Section_debug_line _ => line ".section" [".debug_line","\"\"","%progbits"]
  | .Section_debug_ranges => line ".section" [".debug_ranges","\"\"","%progbits"]
  | .Section_debug_str => line ".section" [".debug_str","\"MS\"","%progbits","1"]
  | .Section_ais_annotation => line ".section" ["\"__compcert_ais_annotations\"","\"\"","%note"]

def initializer (cfg : Config) (names : Names) : InitData → Res String
  | .Init_int8 n => .ok (line ".byte" [toString (n.toNat % 256)])
  | .Init_int16 n => .ok (line ".hword" [toString (n.toNat % 65536)])
  | .Init_int32 n => .ok (line ".word" [toString n.toNat])
  | .Init_int64 n => .ok (words64 cfg.big_endian n)
  | .Init_float32 f => .ok (line ".word" [toString f.to_bits.toNat])
  | .Init_float64 f => .ok (words64 cfg.big_endian f.to_bits)
  | .Init_addrof id ofs => do return line ".word" [← symbolOffset names id ofs]
  | .Init_space n =>
    if n ≤ 0 then .ok "" else .ok (line ".space" [toString n])

def visibility (pub : List Ident) (id : Ident) (s : String) :=
  if id ∈ pub then line ".global" [s] else line ".local" [s]

def size (s : String) := line ".size" [s,". - " ++ s]

def printFunction (cfg : Config) (names : Names) (pub : List Ident)
    (place : Placement) (id : Ident) (f : Asm.Function) : Res String := do
  if place.skip then return ""
  let s ← symbol names id
  let body ← Res.mmap (instruction cfg names id) f.fn_code
  return sectionName (place.section_.getD .Section_text) ++ line ".balign" ["4"] ++ visibility pub id s ++
    line ".type" [s,"%function"] ++ (if cfg.thumb then line ".thumb_func" [] else "") ++
    s ++ ":\n" ++ line ".cfi_startproc" [] ++ String.join body ++ line ".cfi_endproc" [] ++ size s

def uninitialized : Sections.SectionName → Bool
  | .Section_data .Uninit | .Section_small_data .Uninit | .Section_const .Uninit | .Section_small_const .Uninit => true
  | _ => false

def printVariable (cfg : Config) (names : Names) (pub : List Ident)
    (place : Placement) (id : Ident) (v : Globvar Unit) : Res String := do
  if v.gvar_init.isEmpty then return ""
  let s ← symbol names id
  let body ← Res.mmap (initializer cfg names) v.gvar_init
  let sec := place.section_.getD (if v.gvar_readonly then .Section_const .Init else .Section_data .Init)
  match place.common, uninitialized sec, v.gvar_init with
  | true, true, [.Init_space n] =>
    return (if id ∈ pub then "" else line ".local" [s]) ++
      line ".comm" [s,toString n,toString (place.align.getD 8)]
  | _, _, _ =>
  return sectionName sec ++ line ".balign" [toString (place.align.getD 8)] ++ visibility pub id s ++
    line ".type" [s,"%object"] ++ s ++ ":\n" ++ String.join body ++ size s

def printDefinition (cfg : Config) (names : Names) (pub : List Ident) (place : Ident → Placement) :
    Ident × Globdef Asm.Fundef Unit → Res String
  | (id,.Gfun (.Internal f)) => printFunction cfg names pub (place id) id f
  | (_,.Gfun (.External _)) => .ok ""
  | (id,.Gvar v) => printVariable cfg names pub (place id) id v

def printProgram (cfg : Config) (names : Names) (p : Asm.Program)
    (place : Ident → Placement := fun _ => {}) : Res String := do
  if (p.prog_defs.map (fun x => names x.1)).eraseDups.length != p.prog_defs.length then
    .error (msg "duplicate ARM assembly symbols")
  else
    let body ← Res.mmap (printDefinition cfg names p.prog_public place) p.prog_defs
    return prologue cfg ++ String.join body ++ line ".section" [".note.GNU-stack","\"\"","%progbits"]

/-- The experimental entry point starts from a target-specific Mach
    program. The caller supplies the symbol table built by the frontend. -/
def emitMach (cfg : Config) (names : Names) (p : Mach.Program) : Res String := do
  let asm ← Asmgen.transf_program cfg p
  let expanded ← Asmexpand.expand_program cfg asm
  printProgram cfg names expanded

theorem emitMach_inv {cfg : Config} {names : Names} {p : Mach.Program} {source : String}
    (h : emitMach cfg names p = .ok source) :
    ∃ asm expanded, Asmgen.transf_program cfg p = .ok asm ∧
      Asmexpand.expand_program cfg asm = .ok expanded ∧
      printProgram cfg names expanded = .ok source := by
  unfold emitMach at h
  obtain ⟨asm,ha,h⟩ := Res.bind_inversion h
  obtain ⟨expanded,he,h⟩ := Res.bind_inversion h
  exact ⟨asm,expanded,ha,he,h⟩

end LCC.ARM.TargetPrinter
