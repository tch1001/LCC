/-
  LCC — Lean C Compiler
  Port of x86/TargetPrinter.ml (OCaml, unverified in CompCert too):
  printing x86-64 assembly code in GNU `as` (AT&T) syntax.  The three
  x86 platform systems from the OCaml printer are represented explicitly;
  the default configuration still selects the ELF/Linux system.

  Source of truth: /home/degen2/lcc/x86/TargetPrinter.ml

  Design:
  - `Archi.ptr64 = true` in LCC, so every `if Archi.ptr64` branch is
    taken as written in the OCaml (the 32-bit branches are kept where they
    are one-liners, guarded by `Archi.ptr64`, and dropped otherwise).
  - `MacOS_System` and `Cygwin_System` are ported below, together with the
    source-level platform selector.  The shared printer state predates the
    selector and has no indirect-symbol table, so Cygwin derives its deferred
    `.refptr` declarations from the already-emitted `movq` records at its
    epilogue boundary.
  - All output goes through `PrintAsmaux.emit` in the `PM` state monad;
    the mutable OCaml refs (`need_masks`, `jumptables`, the literal
    tables, ...) live in `PrintAsmaux.PState`.
  - Every `assert false` on malformed input prints an assembler comment
    `# <assert false: ...>` instead of raising.
-/
import LCC.Backend.PrintAsmaux

namespace LCC
namespace TargetPrinter

open PrintAsmaux
open Asm

/-! ### Basic printing functions used in definition of the systems -/

/-- `TargetPrinter.int64_reg_name`. -/
def int64_reg_name : ireg → String
  | .RAX => "%rax" | .RBX => "%rbx" | .RCX => "%rcx" | .RDX => "%rdx"
  | .RSI => "%rsi" | .RDI => "%rdi" | .RBP => "%rbp" | .RSP => "%rsp"
  | .R8 => "%r8" | .R9 => "%r9" | .R10 => "%r10" | .R11 => "%r11"
  | .R12 => "%r12" | .R13 => "%r13" | .R14 => "%r14" | .R15 => "%r15"

/-- `TargetPrinter.int32_reg_name`. -/
def int32_reg_name : ireg → String
  | .RAX => "%eax" | .RBX => "%ebx" | .RCX => "%ecx" | .RDX => "%edx"
  | .RSI => "%esi" | .RDI => "%edi" | .RBP => "%ebp" | .RSP => "%esp"
  | .R8 => "%r8d" | .R9 => "%r9d" | .R10 => "%r10d" | .R11 => "%r11d"
  | .R12 => "%r12d" | .R13 => "%r13d" | .R14 => "%r14d" | .R15 => "%r15d"

/-- `TargetPrinter.int8_reg_name`. -/
def int8_reg_name : ireg → String
  | .RAX => "%al" | .RBX => "%bl" | .RCX => "%cl" | .RDX => "%dl"
  | .RSI => "%sil" | .RDI => "%dil" | .RBP => "%bpl" | .RSP => "%spl"
  | .R8 => "%r8b" | .R9 => "%r9b" | .R10 => "%r10b" | .R11 => "%r11b"
  | .R12 => "%r12b" | .R13 => "%r13b" | .R14 => "%r14b" | .R15 => "%r15b"

/-- `TargetPrinter.int16_reg_name`. -/
def int16_reg_name : ireg → String
  | .RAX => "%ax" | .RBX => "%bx" | .RCX => "%cx" | .RDX => "%dx"
  | .RSI => "%si" | .RDI => "%di" | .RBP => "%bp" | .RSP => "%sp"
  | .R8 => "%r8w" | .R9 => "%r9w" | .R10 => "%r10w" | .R11 => "%r11w"
  | .R12 => "%r12w" | .R13 => "%r13w" | .R14 => "%r14w" | .R15 => "%r15w"

/-- `TargetPrinter.float_reg_name`. -/
def float_reg_name : freg → String
  | .XMM0 => "%xmm0" | .XMM1 => "%xmm1" | .XMM2 => "%xmm2" | .XMM3 => "%xmm3"
  | .XMM4 => "%xmm4" | .XMM5 => "%xmm5" | .XMM6 => "%xmm6" | .XMM7 => "%xmm7"
  | .XMM8 => "%xmm8" | .XMM9 => "%xmm9" | .XMM10 => "%xmm10" | .XMM11 => "%xmm11"
  | .XMM12 => "%xmm12" | .XMM13 => "%xmm13" | .XMM14 => "%xmm14" | .XMM15 => "%xmm15"

/-- `TargetPrinter.ireg8`. -/
def ireg8 (r : ireg) : String := int8_reg_name r
/-- `TargetPrinter.ireg16`. -/
def ireg16 (r : ireg) : String := int16_reg_name r
/-- `TargetPrinter.ireg32`. -/
def ireg32 (r : ireg) : String := int32_reg_name r
/-- `TargetPrinter.ireg64`. -/
def ireg64 (r : ireg) : String := int64_reg_name r
/-- `TargetPrinter.ireg` (`ireg64` since `Archi.ptr64`). -/
def ireg (r : ireg) : String := if Archi.ptr64 then ireg64 r else ireg32 r
/-- `TargetPrinter.freg`. -/
def freg (r : freg) : String := float_reg_name r

/-- `TargetPrinter.preg_asm` (`assert false` → `<bad preg>`). -/
def preg_asm (ty : Typ) : preg → String
  | .IR r => if ty = .Tlong then ireg64 r else ireg32 r
  | .FR r => freg r
  | _ => "<bad preg>"

/-- `TargetPrinter.preg_annot`. -/
def preg_annot : preg → String
  | .IR r => if Archi.ptr64 then int64_reg_name r else int32_reg_name r
  | .FR r => float_reg_name r
  | _ => "<bad preg>"

/-- `TargetPrinter.ais_int64_reg_name`. -/
def ais_int64_reg_name : Asm.ireg → String
  | .RAX => "rax" | .RBX => "rbx" | .RCX => "rcx" | .RDX => "rdx"
  | .RSI => "rsi" | .RDI => "rdi" | .RBP => "rbp" | .RSP => "rsp"
  | .R8 => "r8" | .R9 => "r9" | .R10 => "r10" | .R11 => "r11"
  | .R12 => "r12" | .R13 => "r13" | .R14 => "r14" | .R15 => "r15"

/-- `TargetPrinter.ais_int32_reg_name`. -/
def ais_int32_reg_name : Asm.ireg → String
  | .RAX => "eax" | .RBX => "ebx" | .RCX => "ecx" | .RDX => "edx"
  | .RSI => "esi" | .RDI => "edi" | .RBP => "ebp" | .RSP => "esp"
  | .R8 => "r8d" | .R9 => "r9d" | .R10 => "r10d" | .R11 => "r11d"
  | .R12 => "r12d" | .R13 => "r13d" | .R14 => "r14d" | .R15 => "r15d"

/-- `TargetPrinter.preg_ais_annot`. -/
def preg_ais_annot : preg → String
  | .IR r => if Archi.ptr64 then ais_int64_reg_name r else ais_int32_reg_name r
  | .FR r => float_reg_name r
  | _ => "<bad preg>"

/-- `TargetPrinter.z`: `Z.to_string`. -/
def z (n : Int) : String := toString n

/-- `TargetPrinter.data_pointer`. -/
def data_pointer : String := if Archi.ptr64 then ".quad" else ".long"

/-- `TargetPrinter.log2` (base-2 log of a positive integer). -/
def log2 (n : Nat) : Nat := Nat.log2 n

/-! ### Printer functions for ELF (`ELF_System`) -/

namespace ELF_System

/-- The comment delimiter. -/
def comment : String := "#"

/-- `ELF_System.raw_symbol`. -/
def raw_symbol (s : String) : String := s

/-- `ELF_System.symbol`. -/
def symbol (symb : Ident) : PM String := elf_symbol symb

/-- `ELF_System.symbol_paren`: protect a leading `$`. -/
def symbol_paren (symb : Ident) : PM String := do
  let s ← extern_atom symb
  return if s.startsWith "$" then s!"({s})" else s

/-- `ELF_System.symbol_function`: `@PLT` suffix for relocatable symbols. -/
def symbol_function (symb : Ident) : PM String := do
  let s ← symbol_paren symb
  return if (← getCfg).symbol_is_relocatable symb then s ++ "@PLT" else s

/-- `ELF_System.label`. -/
def label (lbl : Nat) : String := elf_label lbl

/-- `ELF_System.name_of_section`.  `common` is `!Clflags.option_fcommon`,
    read by `variable_section`'s default argument. -/
def name_of_section (common : Bool) : SectionName → String
  | .Section_text => ".text"
  | .Section_data i | .Section_small_data i =>
    variable_section ".data" (some ".bss") none common i
  | .Section_const i | .Section_small_const i =>
    variable_section ".section      .rodata" none
      (some ".section    .data.rel.ro,\"aw\",@progbits") common i
  | .Section_string sz => elf_mergeable_string_section sz ".section\t.rodata"
  | .Section_literal sz => elf_mergeable_literal_section sz ".section\t.rodata"
  | .Section_jumptable => ".section\t.rodata"
  | .Section_user s wr ex =>
    s!".section\t\"{s}\",\"a{if wr then "w" else ""}{if ex then "x" else ""}\",@progbits"
  | .Section_debug_info _ => ".section\t.debug_info,\"\",@progbits"
  | .Section_debug_loc => ".section\t.debug_loc,\"\",@progbits"
  | .Section_debug_line _ => ".section\t.debug_line,\"\",@progbits"
  | .Section_debug_abbrev => ".section\t.debug_abbrev,\"\",@progbits"
  | .Section_debug_ranges => ".section\t.debug_ranges,\"\",@progbits"
  | .Section_debug_str => ".section\t.debug_str,\"MS\",@progbits,1"
  | .Section_ais_annotation => ".section\t\"__compcert_ais_annotations\",\"\",@note"

/-- `ELF_System.stack_alignment`. -/
def stack_alignment : Nat := 16

/-- `ELF_System.print_align`. -/
def print_align (n : Nat) : PM Unit := emit s!"\t.align\t{n}\n"

/-- `ELF_System.print_mov_rs`. -/
def print_mov_rs (rd : Asm.ireg) (id : Ident) : PM Unit := do
  if Archi.ptr64 then
    emit s!"\tmovq    {← symbol_paren id}@GOTPCREL(%rip), {ireg64 rd}\n"
  else
    emit s!"\tmovl\t${← symbol_paren id}, {ireg32 rd}\n"

/-- `ELF_System.print_fun_info`. -/
def print_fun_info (name : Ident) : PM Unit := elf_print_fun_info name

/-- `ELF_System.print_var_info`. -/
def print_var_info (name : Ident) : PM Unit := elf_print_var_info name

/-- `ELF_System.print_epilogue`. -/
def print_epilogue : PM Unit := pure ()

/-- `ELF_System.print_comm_decl`. -/
def print_comm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit := do
  emit s!"\t.comm\t{← symbol name}, {sz}, {al}\n"

/-- `ELF_System.print_lcomm_decl`. -/
def print_lcomm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit := do
  emit s!"\t.local\t{← symbol name}\n"
  print_comm_decl name sz al

end ELF_System

/-! ### Printer functions for macOS (`MacOS_System`)

The helpers below are the macOS branches of `backend/PrintAsmaux.ml` and the
corresponding `SYSTEM` implementation in `x86/TargetPrinter.ml`.  The
unsupported-section cases are totalized as assembler comments: the OCaml
implementation raises `assert false` there, while the Lean printer keeps its
pure rendering boundary total and makes the unsupported input visible. -/

/-- macOS literal sections, for the sizes accepted by CompCert. -/
def macos_mergeable_literal_section (sz : Nat) : String :=
  match sz with
  | 0 => ".const"
  | 4 | 8 | 16 => s!".literal{sz}"
  | _ => ".const"

/-- macOS string sections, for the sizes accepted by CompCert. -/
def macos_mergeable_string_section (sz : Nat) : String :=
  match sz with
  | 0 | 2 | 4 => ".const"
  | 1 => ".cstring"
  | _ => ".const"

namespace MacOS_System

def comment : String := "##"

def raw_symbol (s : String) : String := "_" ++ s

def symbol (symb : Ident) : PM String := do
  return raw_symbol (← extern_atom symb)

/-- macOS's leading underscore also protects an atom beginning with `$`. -/
def symbol_paren (symb : Ident) : PM String := symbol symb

def symbol_function (symb : Ident) : PM String := symbol symb

def label (lbl : Nat) : String := "L" ++ toString lbl

def name_of_section (common : Bool) : SectionName → String
  | .Section_text => ".text"
  | .Section_data i | .Section_small_data i =>
    variable_section ".data" none none common i
  | .Section_const i | .Section_small_const i =>
    variable_section ".const" none (some ".const_data") common i
  | .Section_string sz => macos_mergeable_string_section sz
  | .Section_literal sz => macos_mergeable_literal_section sz
  | .Section_jumptable => ".text"
  | .Section_user s writable executable =>
    s!".section\t\"{if writable then "__DATA" else "__TEXT"}\", {s}, {if executable then "regular, pure_instructions" else "regular"}"
  | .Section_debug_info _ => ".section\t__DWARF,__debug_info,regular,debug"
  | .Section_debug_loc => ".section\t__DWARF,__debug_loc,regular,debug"
  | .Section_debug_line _ => ".section\t__DWARF,__debug_line,regular,debug"
  | .Section_debug_str => ".section\t__DWARF,__debug_str,regular,debug"
  | .Section_debug_ranges => ".section\t__DWARF,__debug_ranges,regular,debug"
  | .Section_debug_abbrev => ".section\t__DWARF,__debug_abbrev,regular,debug"
  | .Section_ais_annotation => "## unsupported section: Section_ais_annotation"

def stack_alignment : Nat := 16

def print_align (n : Nat) : PM Unit := emit s!"\t.align\t{log2 n}\n"

def print_mov_rs (rd : Asm.ireg) (id : Ident) : PM Unit := do
  emit s!"\tmovq    {← symbol id}@GOTPCREL(%rip), {ireg64 rd}\n"

def print_fun_info (_name : Ident) : PM Unit := pure ()

def print_var_info (_name : Ident) : PM Unit := pure ()

def print_epilogue : PM Unit := pure ()

def print_comm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit := do
  emit s!"\t.comm\t{← symbol name}, {sz}, {log2 al}\n"

def print_lcomm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit := do
  emit s!"\t.lcomm\t{← symbol name}, {sz}, {log2 al}\n"

end MacOS_System

/-! ### Printer functions for Cygwin (`Cygwin_System`)

Cygwin keeps the COFF-compatible section spelling used by the OCaml target.
The OCaml code stores names for indirect references in a `StringSet` and
flushes that set from `print_epilogue`.  `PState` is shared with the earlier
ELF port and intentionally has no such field.  We preserve the same output
ordering by recovering only the exact `movq .refptr...(%rip)` records emitted
by this system, then sorting and deduplicating them before the flush. -/

namespace Cygwin_System

def comment : String := "#"

def symbol_prefix : String := ""

def raw_symbol (s : String) : String := symbol_prefix ++ s

def symbol (symb : Ident) : PM String := do
  return raw_symbol (← extern_atom symb)

def symbol_paren (symb : Ident) : PM String := do
  let s ← extern_atom symb
  if s.startsWith "$" then return "(" ++ raw_symbol s ++ ")"
  else return raw_symbol s

def symbol_function (symb : Ident) : PM String := symbol_paren symb

def label (lbl : Nat) : String := "L" ++ toString lbl

def name_of_section (common : Bool) : SectionName → String
  | .Section_text => ".text"
  | .Section_data i | .Section_small_data i =>
    variable_section ".data" (some ".bss") none common i
  | .Section_const i | .Section_small_const i =>
    variable_section ".section\t.rdata,\"dr\"" none none common i
  | .Section_string _ | .Section_literal _ => ".section\t.rdata,\"dr\""
  | .Section_jumptable => ".text"
  | .Section_user s writable executable =>
    s!".section\t{s}, \"{if executable then "xr" else if writable then "d" else "dr"}\"\n"
  | .Section_debug_info _ => ".section\t.debug_info,\"dr\""
  | .Section_debug_loc => ".section\t.debug_loc,\"dr\""
  | .Section_debug_line _ => ".section\t.debug_line,\"dr\""
  | .Section_debug_abbrev => ".section\t.debug_abbrev,\"dr\""
  | .Section_debug_ranges => ".section\t.debug_ranges,\"dr\""
  | .Section_debug_str => "# unsupported section: Section_debug_str"
  | .Section_ais_annotation => "# unsupported section: Section_ais_annotation"

def stack_alignment : Nat := 8

def print_align (n : Nat) : PM Unit := emit s!"\t.balign\t{n}\n"

def print_mov_rs (rd : Asm.ireg) (id : Ident) : PM Unit := do
  if Archi.ptr64 then
    let s ← extern_atom id
    emit s!"\tmovq\t.refptr.{s}(%rip), {ireg rd}\n"
  else
    emit "# <assert false: Cygwin print_mov_rs requires ptr64>\n"

def print_fun_info (_name : Ident) : PM Unit := pure ()

def print_var_info (_name : Ident) : PM Unit := pure ()

private def refptr_name (line : String) : Option String :=
  let marker := "\tmovq\t.refptr."
  if line.startsWith marker then
    match (line.drop marker.length).toString.splitOn "(%rip), %" with
    | [name, reg] =>
      if ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp",
          "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"].contains reg then
        some name
      else none
    | _ => none
  else none

private def refptr_names (buf : String) : List String :=
  let (_, names) := (buf.splitOn "\n").foldl (fun (inInlineAsm, names) line =>
    if line = "# begin inline assembly" then
      (true, names)
    else if line = "# end inline assembly" then
      (false, names)
    else if inInlineAsm then
      (true, names)
    else
      (false, match refptr_name line with
        | some name => name :: names
        | none => names)) (false, [])
  names.reverse

private def declare_indirect_symbol (s : String) : PM Unit := do
  emit s!"\t.section\t.rdata$.refptr.{s}, \"dr\"\n"
  emit s!"\t.globl\t.refptr.{s}\n"
  emit "\t.linkonce\tdiscard\n"
  emit s!".refptr.{s}:\n"
  emit s!"\t.quad\t{s}\n"

def print_epilogue : PM Unit := do
  let names := ((refptr_names (← get).buf).eraseDups).mergeSort (fun a b => a ≤ b)
  for name in names do declare_indirect_symbol name

def print_comm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit := do
  emit s!"\t.comm   {← symbol name}, {sz}, {log2 al}\n"

def print_lcomm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit := do
  emit s!"\t.lcomm   {← symbol name}, {sz}, {if Archi.ptr64 then al else log2 al}\n"

end Cygwin_System

/-! ### Platform dispatch

CompCert chooses the `SYSTEM` module once in `sel_target`, immediately before
printing a program.  The Lean printer makes the same choice from the explicit
`PrintAsmaux.Config.system` carried by `PM`.  The pure compatibility constants
below still describe the build-time default target; all stateful rendering
uses `configured_system` instead. -/

inductive Platform : Type where
  | ELF
  | MacOS
  | Cygwin
  deriving DecidableEq, Repr, Inhabited

def platform_of_string : String → Option Platform
  | "linux" | "bsd" => some .ELF
  | "macos" => some .MacOS
  | "cygwin" => some .Cygwin
  | _ => none

def platform_of_configuration : Option Platform :=
  platform_of_string Configuration.system

structure PlatformSystem : Type where
  comment : String
  raw_symbol : String → String
  symbol : Ident → PM String
  symbol_paren : Ident → PM String
  symbol_function : Ident → PM String
  label : Nat → String
  name_of_section : Bool → SectionName → String
  stack_alignment : Nat
  print_align : Nat → PM Unit
  print_mov_rs : Asm.ireg → Ident → PM Unit
  print_fun_info : Ident → PM Unit
  print_var_info : Ident → PM Unit
  print_epilogue : PM Unit
  print_comm_decl : Ident → Int → Nat → PM Unit
  print_lcomm_decl : Ident → Int → Nat → PM Unit

def ELF_System.platform_system : PlatformSystem :=
  { comment := ELF_System.comment
    raw_symbol := ELF_System.raw_symbol
    symbol := ELF_System.symbol
    symbol_paren := ELF_System.symbol_paren
    symbol_function := ELF_System.symbol_function
    label := ELF_System.label
    name_of_section := ELF_System.name_of_section
    stack_alignment := ELF_System.stack_alignment
    print_align := ELF_System.print_align
    print_mov_rs := ELF_System.print_mov_rs
    print_fun_info := ELF_System.print_fun_info
    print_var_info := ELF_System.print_var_info
    print_epilogue := ELF_System.print_epilogue
    print_comm_decl := ELF_System.print_comm_decl
    print_lcomm_decl := ELF_System.print_lcomm_decl }

def MacOS_System.platform_system : PlatformSystem :=
  { comment := MacOS_System.comment
    raw_symbol := MacOS_System.raw_symbol
    symbol := MacOS_System.symbol
    symbol_paren := MacOS_System.symbol_paren
    symbol_function := MacOS_System.symbol_function
    label := MacOS_System.label
    name_of_section := MacOS_System.name_of_section
    stack_alignment := MacOS_System.stack_alignment
    print_align := MacOS_System.print_align
    print_mov_rs := MacOS_System.print_mov_rs
    print_fun_info := MacOS_System.print_fun_info
    print_var_info := MacOS_System.print_var_info
    print_epilogue := MacOS_System.print_epilogue
    print_comm_decl := MacOS_System.print_comm_decl
    print_lcomm_decl := MacOS_System.print_lcomm_decl }

def Cygwin_System.platform_system : PlatformSystem :=
  { comment := Cygwin_System.comment
    raw_symbol := Cygwin_System.raw_symbol
    symbol := Cygwin_System.symbol
    symbol_paren := Cygwin_System.symbol_paren
    symbol_function := Cygwin_System.symbol_function
    label := Cygwin_System.label
    name_of_section := Cygwin_System.name_of_section
    stack_alignment := Cygwin_System.stack_alignment
    print_align := Cygwin_System.print_align
    print_mov_rs := Cygwin_System.print_mov_rs
    print_fun_info := Cygwin_System.print_fun_info
    print_var_info := Cygwin_System.print_var_info
    print_epilogue := Cygwin_System.print_epilogue
    print_comm_decl := Cygwin_System.print_comm_decl
    print_lcomm_decl := Cygwin_System.print_lcomm_decl }

def platform_system : Platform → PlatformSystem
  | .ELF => ELF_System.platform_system
  | .MacOS => MacOS_System.platform_system
  | .Cygwin => Cygwin_System.platform_system

/-- Source-level equivalent of `TargetPrinter.sel_target`. -/
def sel_target : String → Option PlatformSystem := fun system => do
  platform_system <$> platform_of_string system

private def default_system : PlatformSystem :=
  platform_system (platform_of_configuration.getD .ELF)

/-- Resolve the per-render system.  `sel_target` remains the checked explicit
    API; the total printer falls back to ELF for an unsupported string because
    its historical `PM` surface has no error channel. -/
def system_of_string (system : String) : PlatformSystem :=
  (sel_target system).getD ELF_System.platform_system

/-- Select the target system from the immutable printer configuration. -/
def configured_system : PM PlatformSystem := do
  return system_of_string (← getCfg).system

/-! ### `Target(System)`

The OCaml functor does `open System`; here the selected platform's functions
are re-exported under their OCaml names.  Pure constants retain their previous
build-target meaning.  Operations in `PM` select from `Config.system`, and
`platform_of_string`/`sel_target` retain the checked explicit platform API. -/

/-- `Target.comment`. -/
def comment : String := default_system.comment
/-- Per-render `Target.comment`. -/
def configured_comment : PM String := do
  return (← configured_system).comment
/-- `System.raw_symbol`. -/
def raw_symbol (s : String) : String := default_system.raw_symbol s
/-- Per-render `System.raw_symbol`. -/
def configured_raw_symbol (s : String) : PM String := do
  return (← configured_system).raw_symbol s
/-- `Target.symbol`. -/
def symbol (symb : Ident) : PM String := do
  (← configured_system).symbol symb
/-- `System.symbol_paren`. -/
def symbol_paren (symb : Ident) : PM String := do
  (← configured_system).symbol_paren symb
/-- `System.symbol_function`. -/
def symbol_function (symb : Ident) : PM String := do
  (← configured_system).symbol_function symb
/-- `Target.label`. -/
def label (lbl : Nat) : String := default_system.label lbl
/-- Per-render `Target.label`. -/
def configured_label (lbl : Nat) : PM String := do
  return (← configured_system).label lbl
/-- `Target.print_align`. -/
def print_align (n : Nat) : PM Unit := do
  (← configured_system).print_align n
/-- `System.print_mov_rs`. -/
def print_mov_rs (rd : Asm.ireg) (id : Ident) : PM Unit := do
  (← configured_system).print_mov_rs rd id
/-- `Target.print_fun_info`. -/
def print_fun_info (name : Ident) : PM Unit := do
  (← configured_system).print_fun_info name
/-- `Target.print_var_info`. -/
def print_var_info (name : Ident) : PM Unit := do
  (← configured_system).print_var_info name
/-- `Target.default_falignment`. -/
def default_falignment : Nat := 16
/-- `Target.address`. -/
def address : String := if Archi.ptr64 then ".quad" else ".long"

/-- `Target.addressing_gen`. -/
def addressing_gen (ireg : Asm.ireg → String) : addrmode → PM String
  | .Addrmode base shift cst => do
    let c ← match cst with
      | .inl n => pure (z n)
      | .inr (id, ofs) =>
        if Archi.ptr64 then
          -- RIP-relative addressing
          let ofs' := I64.signed ofs
          if ofs' = 0 then return s!"{← symbol_paren id}(%rip)"
          else return s!"({← symbol id} + {ofs'})(%rip)"
        else
          -- Absolute addressing
          let ofs' := I32.signed (BitVec.setWidth 32 ofs)
          if ofs' = 0 then symbol_paren id
          else return s!"({← symbol id} + {ofs'})"
    let tail :=
      match base, shift with
      | none, none => ""
      | some r1, none => s!"({ireg r1})"
      | none, some (r2, sc) => s!"(,{ireg r2},{z sc})"
      | some r1, some (r2, sc) => s!"({ireg r1},{ireg r2},{z sc})"
    return c ++ tail

/-- `Target.addressing32`. -/
def addressing32 (a : addrmode) : PM String := addressing_gen ireg32 a
/-- `Target.addressing64`. -/
def addressing64 (a : addrmode) : PM String := addressing_gen ireg64 a
/-- `Target.addressing`. -/
def addressing (a : addrmode) : PM String := addressing_gen ireg a

/-- `Target.name_of_condition`. -/
def name_of_condition : testcond → String
  | .Cond_e => "e" | .Cond_ne => "ne"
  | .Cond_b => "b" | .Cond_be => "be" | .Cond_ae => "ae" | .Cond_a => "a"
  | .Cond_l => "l" | .Cond_le => "le" | .Cond_ge => "ge" | .Cond_g => "g"
  | .Cond_p => "p" | .Cond_np => "np"

/-- `Target.name_of_neg_condition`. -/
def name_of_neg_condition : testcond → String
  | .Cond_e => "ne" | .Cond_ne => "e"
  | .Cond_b => "ae" | .Cond_be => "a" | .Cond_ae => "b" | .Cond_a => "be"
  | .Cond_l => "ge" | .Cond_le => "g" | .Cond_ge => "l" | .Cond_g => "le"
  | .Cond_p => "np" | .Cond_np => "p"

/-- `Target.name_of_section` (reads `Clflags.option_fcommon` from the
    configuration). -/
def name_of_section (sec : SectionName) : PM String := do
  return (← configured_system).name_of_section (← getCfg).option_fcommon sec

/-- `Target.section` (`section` is a Lean keyword, hence the guillemets). -/
def «section» (sec : SectionName) : PM Unit := do
  emit s!"\t{← name_of_section sec}\n"

/-- `Target.print_file_line`: `.file`/`.loc` directives. -/
def print_file_line (file : String) (line : Nat) : PM Unit :=
  do PrintAsmaux.print_file_line (← configured_comment) file line

/-- `System.print_comm_decl`. -/
def print_comm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit :=
  do (← configured_system).print_comm_decl name sz al
/-- `System.print_lcomm_decl`. -/
def print_lcomm_decl (name : Ident) (sz : Int) (al : Nat) : PM Unit :=
  do (← configured_system).print_lcomm_decl name sz al

/-- `Target.rip_rel`. -/
def rip_rel : String := if Archi.ptr64 then "(%rip)" else ""

/-- `Target.intconst64`: large 64-bit immediates go to the literal pool. -/
def intconst64 (n : Int64) : PM String := do
  let n1 := n
  let n2 : Int32 := BitVec.setWidth 32 n1
  if n1 = BitVec.signExtend 64 n2 then
    -- fits in a 32-bit signed integer, can use as immediate
    return s!"${I32.signed n2}"
  else
    -- put the constant in memory and use a PC-relative memory operand
    let lbl ← label_literal64 n1
    return s!"{← configured_label lbl}(%rip)"

/-- Comment emitted where the OCaml printer would `assert false`. -/
def assert_false (what : String) : PM Unit :=
  do emit s!"{← configured_comment} <assert false: {what}>\n"

/-! ### Printing of instructions

Reminder on X86 assembly syntaxes:
```
                              AT&T syntax         Intel syntax
                              (used by GNU as)    (used in reference manuals)
   dst <- op(src)             op src, dst         op dst, src
   dst <- op(dst, src2)       op src2, dst        op dst, src2
   dst <- op(dst, src2, src3) op src3, src2, dst  op dst, src2, src3
```
-/

/-- `Target.print_instruction`. -/
def print_instruction : instruction → PM Unit
  -- Moves
  | .Pmov_rr rd r1 =>
    if Archi.ptr64 then emit s!"\tmovq\t{ireg64 r1}, {ireg64 rd}\n"
    else emit s!"\tmovl\t{ireg32 r1}, {ireg32 rd}\n"
  | .Pmovl_ri rd n => emit s!"\tmovl\t${coqint n}, {ireg32 rd}\n"
  | .Pmovq_ri rd n =>
    let n1 := n
    let n2 : Int32 := BitVec.setWidth 32 n1
    if n1 >>> (32 : Nat) = 0 then emit s!"\tmovl\t${I64.signed n1}, {ireg32 rd}\n"
    else if n1 = BitVec.signExtend 64 n2 then emit s!"\tmovq\t${I32.signed n2}, {ireg64 rd}\n"
    else emit s!"\tmovabsq\t${I64.signed n1}, {ireg64 rd}\n"
  | .Pmov_rs rd id => print_mov_rs rd id
  | .Pmovl_rm rd a => do emit s!"\tmovl\t{← addressing a}, {ireg32 rd}\n"
  | .Pmovq_rm rd a => do emit s!"\tmovq\t{← addressing a}, {ireg64 rd}\n"
  | .Pmov_rm_a rd a => do
    if Archi.ptr64 then emit s!"\tmovq\t{← addressing a}, {ireg64 rd}\n"
    else emit s!"\tmovl\t{← addressing a}, {ireg32 rd}\n"
  | .Pmovl_mr a r1 => do emit s!"\tmovl\t{ireg32 r1}, {← addressing a}\n"
  | .Pmovq_mr a r1 => do emit s!"\tmovq\t{ireg64 r1}, {← addressing a}\n"
  | .Pmov_mr_a a r1 => do
    if Archi.ptr64 then emit s!"\tmovq\t{ireg64 r1}, {← addressing a}\n"
    else emit s!"\tmovl\t{ireg32 r1}, {← addressing a}\n"
  | .Pmovsd_ff rd r1 => emit s!"\tmovapd\t{freg r1}, {freg rd}\n"
  | .Pmovsd_fi rd n => do
    let b := Float.to_bits n
    let lbl ← label_literal64 b
    emit s!"\tmovsd\t{← configured_label lbl}{rip_rel}, {freg rd} {← configured_comment} {float_g18 n}\n"
  | .Pmovsd_fm rd a | .Pmovsd_fm_a rd a => do
    emit s!"\tmovsd\t{← addressing a}, {freg rd}\n"
  | .Pmovsd_mf a r1 | .Pmovsd_mf_a a r1 => do
    emit s!"\tmovsd\t{freg r1}, {← addressing a}\n"
  | .Pmovss_fi rd n => do
    let b := Float32'.to_bits n
    let lbl ← label_literal32 b
    emit s!"\tmovss\t{← configured_label lbl}{rip_rel}, {freg rd} {← configured_comment} {single_g18 n}\n"
  | .Pmovss_fm rd a => do emit s!"\tmovss\t{← addressing a}, {freg rd}\n"
  | .Pmovss_mf a r1 => do emit s!"\tmovss\t{freg r1}, {← addressing a}\n"
  | .Pfldl_m a => do emit s!"\tfldl\t{← addressing a}\n"
  | .Pfstpl_m a => do emit s!"\tfstpl\t{← addressing a}\n"
  | .Pflds_m a => do emit s!"\tflds\t{← addressing a}\n"
  | .Pfstps_m a => do emit s!"\tfstps\t{← addressing a}\n"
  -- Moves with conversion
  | .Pmovb_mr a r1 => do emit s!"\tmovb\t{ireg8 r1}, {← addressing a}\n"
  | .Pmovw_mr a r1 => do emit s!"\tmovw\t{ireg16 r1}, {← addressing a}\n"
  | .Pmovzb_rr rd r1 => emit s!"\tmovzbl\t{ireg8 r1}, {ireg32 rd}\n"
  | .Pmovzb_rm rd a => do emit s!"\tmovzbl\t{← addressing a}, {ireg32 rd}\n"
  | .Pmovsb_rr rd r1 => emit s!"\tmovsbl\t{ireg8 r1}, {ireg32 rd}\n"
  | .Pmovsb_rm rd a => do emit s!"\tmovsbl\t{← addressing a}, {ireg32 rd}\n"
  | .Pmovzw_rr rd r1 => emit s!"\tmovzwl\t{ireg16 r1}, {ireg32 rd}\n"
  | .Pmovzw_rm rd a => do emit s!"\tmovzwl\t{← addressing a}, {ireg32 rd}\n"
  | .Pmovsw_rr rd r1 => emit s!"\tmovswl\t{ireg16 r1}, {ireg32 rd}\n"
  | .Pmovsw_rm rd a => do emit s!"\tmovswl\t{← addressing a}, {ireg32 rd}\n"
  | .Pmovzl_rr rd r1 => emit s!"\tmovl\t{ireg32 r1}, {ireg32 rd}\n"
    -- movl sets the high 32 bits of the destination to zero
  | .Pmovsl_rr rd r1 => emit s!"\tmovslq\t{ireg32 r1}, {ireg64 rd}\n"
  | .Pmovls_rr _ => pure ()   -- nothing to do
  | .Pcvtsd2ss_ff rd r1 => emit s!"\tcvtsd2ss {freg r1}, {freg rd}\n"
  | .Pcvtss2sd_ff rd r1 => emit s!"\tcvtss2sd {freg r1}, {freg rd}\n"
  | .Pcvttsd2si_rf rd r1 => emit s!"\tcvttsd2si {freg r1}, {ireg32 rd}\n"
  | .Pcvtsi2sd_fr rd r1 => emit s!"\tcvtsi2sd {ireg32 r1}, {freg rd}\n"
  | .Pcvttss2si_rf rd r1 => emit s!"\tcvttss2si {freg r1}, {ireg32 rd}\n"
  | .Pcvtsi2ss_fr rd r1 => emit s!"\tcvtsi2ss {ireg32 r1}, {freg rd}\n"
  | .Pcvttsd2sl_rf rd r1 => emit s!"\tcvttsd2si {freg r1}, {ireg64 rd}\n"
  | .Pcvtsl2sd_fr rd r1 => emit s!"\tcvtsi2sdq {ireg64 r1}, {freg rd}\n"
  | .Pcvttss2sl_rf rd r1 => emit s!"\tcvttss2si {freg r1}, {ireg64 rd}\n"
  | .Pcvtsl2ss_fr rd r1 => emit s!"\tcvtsi2ssq {ireg64 r1}, {freg rd}\n"
  -- Arithmetic and logical operations over integers
  | .Pleal rd a => do emit s!"\tleal\t{← addressing32 a}, {ireg32 rd}\n"
  | .Pleaq rd a => do emit s!"\tleaq\t{← addressing64 a}, {ireg64 rd}\n"
  | .Pnegl rd => emit s!"\tnegl\t{ireg32 rd}\n"
  | .Pnegq rd => emit s!"\tnegq\t{ireg64 rd}\n"
  | .Paddl_ri res n => emit s!"\taddl\t${coqint n}, {ireg32 res}\n"
  | .Paddq_ri res n => do emit s!"\taddq\t{← intconst64 n}, {ireg64 res}\n"
  | .Psubl_rr rd r1 => emit s!"\tsubl\t{ireg32 r1}, {ireg32 rd}\n"
  | .Psubq_rr rd r1 => emit s!"\tsubq\t{ireg64 r1}, {ireg64 rd}\n"
  | .Pimull_rr rd r1 => emit s!"\timull\t{ireg32 r1}, {ireg32 rd}\n"
  | .Pimulq_rr rd r1 => emit s!"\timulq\t{ireg64 r1}, {ireg64 rd}\n"
  | .Pimull_ri rd n => emit s!"\timull\t${coqint n}, {ireg32 rd}\n"
  | .Pimulq_ri rd n => do emit s!"\timulq\t{← intconst64 n}, {ireg64 rd}\n"
  | .Pimull_r r1 => emit s!"\timull\t{ireg32 r1}\n"
  | .Pimulq_r r1 => emit s!"\timulq\t{ireg64 r1}\n"
  | .Pmull_r r1 => emit s!"\tmull\t{ireg32 r1}\n"
  | .Pmulq_r r1 => emit s!"\tmulq\t{ireg64 r1}\n"
  | .Pcltd => emit "\tcltd\n"
  | .Pcqto => emit "\tcqto\n"
  | .Pdivl r1 => emit s!"\tdivl\t{ireg32 r1}\n"
  | .Pdivq r1 => emit s!"\tdivq\t{ireg64 r1}\n"
  | .Pidivl r1 => emit s!"\tidivl\t{ireg32 r1}\n"
  | .Pidivq r1 => emit s!"\tidivq\t{ireg64 r1}\n"
  | .Pandl_rr rd r1 => emit s!"\tandl\t{ireg32 r1}, {ireg32 rd}\n"
  | .Pandq_rr rd r1 => emit s!"\tandq\t{ireg64 r1}, {ireg64 rd}\n"
  | .Pandl_ri rd n => emit s!"\tandl\t${coqint n}, {ireg32 rd}\n"
  | .Pandq_ri rd n => do emit s!"\tandq\t{← intconst64 n}, {ireg64 rd}\n"
  | .Porl_rr rd r1 => emit s!"\torl\t{ireg32 r1}, {ireg32 rd}\n"
  | .Porq_rr rd r1 => emit s!"\torq\t{ireg64 r1}, {ireg64 rd}\n"
  | .Porl_ri rd n => emit s!"\torl\t${coqint n}, {ireg32 rd}\n"
  | .Porq_ri rd n => do emit s!"\torq\t{← intconst64 n}, {ireg64 rd}\n"
  | .Pxorl_r rd => emit s!"\txorl\t{ireg32 rd}, {ireg32 rd}\n"
  | .Pxorq_r rd => emit s!"\txorq\t{ireg64 rd}, {ireg64 rd}\n"
  | .Pxorl_rr rd r1 => emit s!"\txorl\t{ireg32 r1}, {ireg32 rd}\n"
  | .Pxorq_rr rd r1 => emit s!"\txorq\t{ireg64 r1}, {ireg64 rd}\n"
  | .Pxorl_ri rd n => emit s!"\txorl\t${coqint n}, {ireg32 rd}\n"
  | .Pxorq_ri rd n => do emit s!"\txorq\t{← intconst64 n}, {ireg64 rd}\n"
  | .Pnotl rd => emit s!"\tnotl\t{ireg32 rd}\n"
  | .Pnotq rd => emit s!"\tnotq\t{ireg64 rd}\n"
  | .Psall_rcl rd => emit s!"\tsall\t%cl, {ireg32 rd}\n"
  | .Psalq_rcl rd => emit s!"\tsalq\t%cl, {ireg64 rd}\n"
  | .Psall_ri rd n => emit s!"\tsall\t${coqint n}, {ireg32 rd}\n"
  | .Psalq_ri rd n => emit s!"\tsalq\t${coqint n}, {ireg64 rd}\n"
  | .Pshrl_rcl rd => emit s!"\tshrl\t%cl, {ireg32 rd}\n"
  | .Pshrq_rcl rd => emit s!"\tshrq\t%cl, {ireg64 rd}\n"
  | .Pshrl_ri rd n => emit s!"\tshrl\t${coqint n}, {ireg32 rd}\n"
  | .Pshrq_ri rd n => emit s!"\tshrq\t${coqint n}, {ireg64 rd}\n"
  | .Psarl_rcl rd => emit s!"\tsarl\t%cl, {ireg32 rd}\n"
  | .Psarq_rcl rd => emit s!"\tsarq\t%cl, {ireg64 rd}\n"
  | .Psarl_ri rd n => emit s!"\tsarl\t${coqint n}, {ireg32 rd}\n"
  | .Psarq_ri rd n => emit s!"\tsarq\t${coqint n}, {ireg64 rd}\n"
  | .Pshld_ri rd r1 n => emit s!"\tshldl\t${coqint n}, {ireg32 r1}, {ireg32 rd}\n"
  | .Prorl_ri rd n => emit s!"\trorl\t${coqint n}, {ireg32 rd}\n"
  | .Prorq_ri rd n => emit s!"\trorq\t${coqint n}, {ireg64 rd}\n"
  | .Pcmpl_rr r1 r2 => emit s!"\tcmpl\t{ireg32 r2}, {ireg32 r1}\n"
  | .Pcmpq_rr r1 r2 => emit s!"\tcmpq\t{ireg64 r2}, {ireg64 r1}\n"
  | .Pcmpl_ri r1 n => emit s!"\tcmpl\t${coqint n}, {ireg32 r1}\n"
  | .Pcmpq_ri r1 n => do emit s!"\tcmpq\t{← intconst64 n}, {ireg64 r1}\n"
  | .Ptestl_rr r1 r2 => emit s!"\ttestl\t{ireg32 r2}, {ireg32 r1}\n"
  | .Ptestq_rr r1 r2 => emit s!"\ttestq\t{ireg64 r2}, {ireg64 r1}\n"
  | .Ptestl_ri r1 n => emit s!"\ttestl\t${coqint n}, {ireg32 r1}\n"
  | .Ptestq_ri r1 n => do emit s!"\ttestl\t{← intconst64 n}, {ireg64 r1}\n"
    -- (sic: `testl` with a 64-bit register, as in the OCaml)
  | .Pcmov c rd r1 => emit s!"\tcmov{name_of_condition c}\t{ireg r1}, {ireg rd}\n"
  | .Psetcc c rd => do
    emit s!"\tset{name_of_condition c}\t{ireg8 rd}\n"
    emit s!"\tmovzbl\t{ireg8 rd}, {ireg32 rd}\n"
  -- Arithmetic operations over floats
  | .Paddd_ff rd r1 => emit s!"\taddsd\t{freg r1}, {freg rd}\n"
  | .Psubd_ff rd r1 => emit s!"\tsubsd\t{freg r1}, {freg rd}\n"
  | .Pmuld_ff rd r1 => emit s!"\tmulsd\t{freg r1}, {freg rd}\n"
  | .Pdivd_ff rd r1 => emit s!"\tdivsd\t{freg r1}, {freg rd}\n"
  | .Pnegd rd => do
    modify fun st => { st with need_masks := true }
    emit s!"\txorpd\t{← configured_raw_symbol "__negd_mask"}{rip_rel}, {freg rd}\n"
  | .Pabsd rd => do
    modify fun st => { st with need_masks := true }
    emit s!"\tandpd\t{← configured_raw_symbol "__absd_mask"}{rip_rel}, {freg rd}\n"
  | .Pcomisd_ff r1 r2 => emit s!"\tcomisd\t{freg r2}, {freg r1}\n"
  | .Pxorpd_f rd => emit s!"\txorpd\t{freg rd}, {freg rd}\n"
  | .Padds_ff rd r1 => emit s!"\taddss\t{freg r1}, {freg rd}\n"
  | .Psubs_ff rd r1 => emit s!"\tsubss\t{freg r1}, {freg rd}\n"
  | .Pmuls_ff rd r1 => emit s!"\tmulss\t{freg r1}, {freg rd}\n"
  | .Pdivs_ff rd r1 => emit s!"\tdivss\t{freg r1}, {freg rd}\n"
  | .Pnegs rd => do
    modify fun st => { st with need_masks := true }
    emit s!"\txorpd\t{← configured_raw_symbol "__negs_mask"}{rip_rel}, {freg rd}\n"
  | .Pabss rd => do
    modify fun st => { st with need_masks := true }
    emit s!"\tandpd\t{← configured_raw_symbol "__abss_mask"}{rip_rel}, {freg rd}\n"
  | .Pcomiss_ff r1 r2 => emit s!"\tcomiss\t{freg r2}, {freg r1}\n"
  | .Pxorps_f rd => emit s!"\txorpd\t{freg rd}, {freg rd}\n"
  -- Branches and calls
  | .Pjmp_l l => do emit s!"\tjmp\t{← configured_label (← transl_label l)}\n"
  | .Pjmp_s f _ => do emit s!"\tjmp\t{← symbol_function f}\n"
  | .Pjmp_r r _ => emit s!"\tjmp\t*{ireg r}\n"
  | .Pjcc c l => do
    let l ← transl_label l
    emit s!"\tj{name_of_condition c}\t{← configured_label l}\n"
  | .Pjcc2 c1 c2 l => do
    let l ← transl_label l
    let l' ← new_label
    emit s!"\tj{name_of_neg_condition c1}\t{← configured_label l'}\n"
    emit s!"\tj{name_of_condition c2}\t{← configured_label l}\n"
    emit s!"{← configured_label l'}:\n"
  | .Pjmptbl r tbl => do
    let l ← new_label
    modify fun st => { st with jumptables := (l, tbl) :: st.jumptables }
    if Archi.ptr64 then
      let (tmp1, tmp2) := if r = .RAX then (Ireg.RDX, Ireg.RAX) else (Ireg.RAX, Ireg.RDX)
      emit s!"\tleaq\t{← configured_label l}(%rip), {ireg tmp1}\n"
      emit s!"\tmovslq\t({ireg tmp1}, {ireg r}, 4), {ireg tmp2}\n"
      emit s!"\taddq\t{ireg tmp2}, {ireg tmp1}\n"
      emit s!"\tjmp\t*{ireg tmp1}\n"
    else
      emit s!"\tjmp\t*{← configured_label l}(, {ireg r}, 4)\n"
  | .Pcall_s f sg => do
    emit s!"\tcall\t{← symbol_function f}\n"
    if !Archi.ptr64 && sg.sig_cc.cc_structret then emit "\tpushl\t%eax\n"
  | .Pcall_r r sg => do
    emit s!"\tcall\t*{ireg r}\n"
    if !Archi.ptr64 && sg.sig_cc.cc_structret then emit "\tpushl\t%eax\n"
  | .Pret => do
    if !Archi.ptr64 && (← get).current_function_sig.sig_cc.cc_structret then
      emit "\tmovl\t4(%esp), %eax\n"
      emit "\tret\t$4\n"
    else
      emit "\tret\n"
  -- Instructions produced by Asmexpand
  | .Padcl_ri res n => emit s!"  \tadcl\t${coqint n}, {ireg32 res}\n"
  | .Padcl_rr res a1 => emit s!"  \tadcl\t{ireg32 a1}, {ireg32 res}\n"
  | .Paddl_rr res a1 => emit s!"\taddl\t{ireg32 a1}, {ireg32 res}\n"
  | .Paddl_mi addr n => do emit s!"\taddl\t${coqint n}, {← addressing addr}\n"
  | .Pbsfl res a1 => emit s!"\tbsfl\t{ireg32 a1}, {ireg32 res}\n"
  | .Pbsfq res a1 => emit s!"\tbsfq\t{ireg64 a1}, {ireg64 res}\n"
  | .Pbsrl res a1 => emit s!"\tbsrl\t{ireg32 a1}, {ireg32 res}\n"
  | .Pbsrq res a1 => emit s!"\tbsrq\t{ireg64 a1}, {ireg64 res}\n"
  | .Pbswap64 res => emit s!"\tbswap\t{ireg64 res}\n"
  | .Pbswap32 res => emit s!"\tbswap\t{ireg32 res}\n"
  | .Pbswap16 res => emit s!"\trolw\t$8, {ireg16 res}\n"
  | .Pcfi_adjust sz => cfi_adjust sz
  | .Pfmadd132 res a1 a2 => emit s!"\tvfmadd132sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfmadd213 res a1 a2 => emit s!"\tvfmadd213sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfmadd231 res a1 a2 => emit s!"\tvfmadd231sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfmsub132 res a1 a2 => emit s!"\tvfmsub132sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfmsub213 res a1 a2 => emit s!"\tvfmsub213sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfmsub231 res a1 a2 => emit s!"\tvfmsub231sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfnmadd132 res a1 a2 => emit s!"\tvfnmadd132sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfnmadd213 res a1 a2 => emit s!"\tvfnmadd213sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfnmadd231 res a1 a2 => emit s!"\tvfnmadd231sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfnmsub132 res a1 a2 => emit s!"\tvfnmsub132sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfnmsub213 res a1 a2 => emit s!"\tvfnmsub213sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pfnmsub231 res a1 a2 => emit s!"\tvfnmsub231sd\t{freg a2}, {freg a1}, {freg res}\n"
  | .Pmaxsd res a1 => emit s!"\tmaxsd\t{freg a1}, {freg res}\n"
  | .Pminsd res a1 => emit s!"\tminsd\t{freg a1}, {freg res}\n"
  | .Pmovb_rm rd a => do emit s!"\tmovb\t{← addressing a}, {ireg8 rd}\n"
  | .Pmovq_rf rd r1 => emit s!"\tmovq\t{freg r1}, {ireg64 rd}\n"
  | .Pmovsq_mr a rs => do emit s!"\tmovq\t{freg rs}, {← addressing a}\n"
  | .Pmovsq_rm rd a => do emit s!"\tmovq\t{← addressing a}, {freg rd}\n"
  | .Pmovsb => emit "\tmovsb\n"
  | .Pmovsw => emit "\tmovsw\n"
  | .Pmovw_rm rd a => do emit s!"\tmovw\t{← addressing a}, {ireg16 rd}\n"
  | .Pnop => emit "\tnop\n"
  | .Prep_movsl => emit "\trep\tmovsl\n"
  | .Psbbl_rr res a1 => emit s!"\tsbbl\t{ireg32 a1}, {ireg32 res}\n"
  | .Psqrtsd res a1 => emit s!"\tsqrtsd\t{freg a1}, {freg res}\n"
  | .Psubl_ri res n => emit s!"\tsubl\t${coqint n}, {ireg32 res}\n"
  | .Psubq_ri res n => do emit s!"\tsubq\t{← intconst64 n}, {ireg64 res}\n"
  -- Pseudo-instructions
  | .Plabel l => do emit s!"{← configured_label (← transl_label l)}:\n"
  | .Pallocframe _ _ _ => assert_false "Pallocframe (Asmexpand should have expanded it)"
  | .Pfreeframe _ _ _ => assert_false "Pfreeframe (Asmexpand should have expanded it)"
  | .Pbuiltin ef args res => do
    match ef with
    | .EF_annot kind txt _ =>
      match kind.toNat with
      | 1 =>
        let annot := annot_text preg_annot "esp" (← getCfg).atomTable txt args
        emit s!"{← configured_comment} annotation: {quote_string annot}\n"
      | 2 =>
        let lbl ← new_label
        emit s!"{← configured_label lbl}:\n"
        let sp := if Archi.ptr64 then "rsp" else "esp"
        AisAnnot.add_ais_annot lbl preg_ais_annot sp txt args
      | _ => assert_false "EF_annot kind"
    | .EF_debug kind txt _ => do
      print_debug_info (← configured_comment) TargetPrinter.print_file_line preg_annot "%esp"
        kind.toNat (← extern_atom txt) args
    | .EF_inline_asm txt sg _ => do
      emit s!"{← configured_comment} begin inline assembly\n\t"
      print_inline_asm preg_asm txt sg args res
      emit s!"{← configured_comment} end inline assembly\n"
    | _ => assert_false "Pbuiltin (Asmexpand should have expanded it)"

/-- `Target.print_jumptable`.  Tables are printed most recent first, as
    the OCaml iterates the `jumptables` list in its natural order. -/
def print_jumptable (jmptbl : SectionName) : PM Unit := do
  let tables := (← get).jumptables
  if tables ≠ [] then
    «section» jmptbl
    print_align 4
    for (lbl, tbl) in tables do
      emit s!"{← configured_label lbl}:"
      for l in tbl do
        if Archi.ptr64 then
          emit s!"\t.long\t{← configured_label (← transl_label l)} - {← configured_label lbl}\n"
        else
          emit s!"\t.long\t{← configured_label (← transl_label l)}\n"
    modify fun st => { st with jumptables := [] }

/-- `Target.print_comm_symb`. -/
def print_comm_symb (sz : Int) (name : Ident) (align : Nat) : PM Unit := do
  if (← getCfg).atom_is_static name then print_lcomm_decl name sz align
  else print_comm_decl name sz align

/-- `Target.print_instructions`. -/
def print_instructions (fn : Asm.function) : PM Unit := do
  modify fun st => { st with current_function_sig := fn.fn_sig }
  for i in fn.fn_code do print_instruction i

/-- `Target.print_optional_fun_info`. -/
def print_optional_fun_info : PM Unit := pure ()

/-- `Target.print_prologue`. -/
def print_prologue : PM Unit := do
  modify fun st => { st with need_masks := false }
  if (← getCfg).option_g then
    «section» .Section_text
    cfi_section

/-! The target epilogue is split so the outer printer can perform the
    `Debug.compute_gnu_file_enum` callback at the same point as CompCert's
    OCaml printer, before switching back to `.text`. -/

/-- Target epilogue content that does not depend on debug-file enumeration. -/
def print_epilogue_core : PM Unit := do
  if (← get).need_masks then
    «section» (.Section_literal 16)
    print_align 16
    emit s!"{← configured_raw_symbol "__negd_mask"}:\t.quad   0x8000000000000000, 0\n"
    emit s!"{← configured_raw_symbol "__absd_mask"}:\t.quad   0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF\n"
    emit s!"{← configured_raw_symbol "__negs_mask"}:\t.long   0x80000000, 0, 0, 0\n"
    emit s!"{← configured_raw_symbol "__abss_mask"}:\t.long   0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF\n"
  (← configured_system).print_epilogue

/-- `Target.print_epilogue` for callers without a debug collector. -/
def print_epilogue : PM Unit := do
  print_epilogue_core
  if (← getCfg).option_g then
    «section» .Section_text

/-! ### Focused platform checks -/

private def evalPrinter {α : Type} (cfg : Config) (action : PM α) : α :=
  (action { cfg := cfg }).1

private def renderPrinter (cfg : Config) (action : PM Unit) : String :=
  (action { cfg := cfg }).2.buf

private def cygwinRefptrCheck : String :=
  renderPrinter { system := "cygwin", atomTable := fun _ => "real_target" } do
    emit "# begin inline assembly\n\tmovq\t.refptr.inline_only(%rip), %rax\n# end inline assembly\n"
    print_mov_rs .RDX .xH
    print_epilogue_core

#guard platform_of_string "linux" == some .ELF
#guard platform_of_string "bsd" == some .ELF
#guard platform_of_string "macos" == some .MacOS
#guard platform_of_string "cygwin" == some .Cygwin
#guard platform_of_string "unsupported" == none
#guard MacOS_System.name_of_section true (.Section_literal 8) == ".literal8"
#guard MacOS_System.name_of_section true (.Section_string 1) == ".cstring"
#guard MacOS_System.name_of_section true (.Section_user "__my_data" true false) ==
  ".section\t\"__DATA\", __my_data, regular"
#guard MacOS_System.name_of_section true (.Section_user "__my_text" false true) ==
  ".section\t\"__TEXT\", __my_text, regular, pure_instructions"
#guard Cygwin_System.name_of_section true (.Section_user "x" true false) ==
  ".section\tx, \"d\"\n"
#guard renderPrinter { system := "linux" }
    («section» (.Section_user "name with space" false false)) =
  "\t.section\t\"name with space\",\"a\",@progbits\n"
#guard renderPrinter { system := "cygwin" }
    («section» (.Section_user "name.with$dollar" false true)) =
  "\t.section\tname.with$dollar, \"xr\"\n\n"
#guard evalPrinter { system := "linux", atomTable := fun _ => "$cash" }
    (addressing (.Addrmode none none (.inr (.xH, POfs.zero)))) =
  "($cash)(%rip)"
#guard evalPrinter { system := "linux", atomTable := fun _ => "$cash" }
    (addressing (.Addrmode none none (.inr (.xH, POfs.repr (-8))))) =
  "($cash + -8)(%rip)"
#guard evalPrinter { system := "macos", atomTable := fun _ => "$cash" }
    (addressing (.Addrmode none none (.inr (.xH, POfs.zero)))) =
  "_$cash(%rip)"
#guard renderPrinter { system := "macos", atomTable := fun _ => "$cash" }
    (print_lcomm_decl .xH 9 8) =
  "\t.lcomm\t_$cash, 9, 3\n"
#guard cygwinRefptrCheck =
  "# begin inline assembly\n\tmovq\t.refptr.inline_only(%rip), %rax\n# end inline assembly\n" ++
  "\tmovq\t.refptr.real_target(%rip), %rdx\n" ++
  "\t.section\t.rdata$.refptr.real_target, \"dr\"\n" ++
  "\t.globl\t.refptr.real_target\n" ++
  "\t.linkonce\tdiscard\n" ++
  ".refptr.real_target:\n" ++
  "\t.quad\treal_target\n"

end TargetPrinter
end LCC
