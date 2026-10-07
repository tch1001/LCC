/-
  LCC — Lean C Compiler
  Port of `cfrontend/CPragmas.ml`.

  CompCert installs this module through the mutable
  `C2C.process_pragma_hook` reference.  Here the same behavior is a pure
  state transformer: its `State` is an adapter-friendly record containing
  exactly the section, atom, register, and diagnostic state that the C2C
  hook threads.  `LCC.Cfrontend.C2C.process_pragma` is that adapter — it
  runs `process_pragma` on the projection of `C2C.State` and replays the
  retained messages as `Diagnostics` messages.
-/
import LCC.Common.Sections
import LCC.Lib.Tokenize
import LCC.X86.Conventions1
import LCC.X86.Machregsaux
import LCC.Cfrontend.Atoms

namespace LCC.Cfrontend.CPragmas

open LCC

private def isAsciiLetter (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isCIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
      (isAsciiLetter c || c == '_') &&
        rest.all (fun d => isAsciiLetter d || isAsciiDigit d || d == '_')

/-- The diagnostic kind emitted by a pragma hook. -/
inductive MessageKind : Type where
  | error
  | warning
  deriving DecidableEq, Repr, Inhabited

/-- A diagnostic retained by the pure hook; newest messages come first. -/
structure Message : Type where
  kind : MessageKind
  text : String
  deriving DecidableEq, Repr, Inhabited

/-- The explicit state corresponding to `Sections`, `Camlcoq` atoms, and
    `CPragmas.reserved_registers`. -/
structure State : Type where
  sections : Sections.State := Sections.initialize
  atoms : Atoms.Table := {}
  reserved_registers : List mreg := []
  messages : List Message := []
  deriving Inhabited

private def error (st : State) (text : String) : State :=
  { st with messages := ⟨.error, text⟩ :: st.messages }

private def warning (st : State) (text : String) : State :=
  { st with messages := ⟨.warning, text⟩ :: st.messages }

/-- Diagnostics in source order. -/
def messages_in_order (st : State) : List Message := st.messages.reverse

/-! ## `#pragma section` -/

/-- Pure state update for a `section` pragma after tokenization. -/
def process_section_pragma (st : State)
    (classname istring ustring addrmode accmode : String) : State :=
  let sections := Sections.define_section st.sections classname
    (iname := if istring == "" then none else some istring)
    (uname := if ustring == "" then none else some ustring)
    (writable := if accmode == "" then none else some (accmode.toList.contains 'W'))
    (executable := if accmode == "" then none else some (accmode.toList.contains 'X'))
    (access :=
      if addrmode == "" then none
      else if addrmode == "near-data" then some .Access_near
      else if addrmode == "far-data" then some .Access_far
      else some .Access_default)
  { st with sections := sections }

/-! ## `#pragma use_section` -/

/-- Process one symbol in a `use_section` pragma.  CompCert deliberately
    ignores comma and semicolon separators emitted by some preprocessors. -/
def process_use_section_pragma (st : State) (classname id : String) : State :=
  if id == "," || id == ";" then
    st
  else
    let st :=
      if isCIdent id then st
      else error st s!"bad identifier `{id}' in #pragma use_section"
    let (atom, atoms) := Atoms.intern_string st.atoms id
    let st := { st with atoms := atoms }
    match Sections.use_section_for st.sections atom classname with
    | some sections => { st with sections := sections }
    | none => error st s!"unknown section name `{classname}'"

/-! ## `#pragma reserve_register` -/

/-- Validate and record one reserved register. -/
def process_reserve_register_pragma (st : State) (name : String) : State :=
  match Machregsaux.register_by_name name with
  | none => error st "unknown register in `reserve_register' pragma"
  | some r =>
      if is_callee_save r then
        { st with reserved_registers := r :: st.reserved_registers }
      else
        error st "cannot reserve this register (not a callee-save)"

/-! ## Dispatch and lifecycle -/

/-- The explicit replacement for CompCert's mutable pragma hook.
    The boolean says whether the pragma was recognized. -/
def process_pragma (name : String) (st : State) : State × Bool :=
  match LCC.Tokenize.string name with
  | ["section", classname, istring, ustring, addrmode, accmode] =>
      (process_section_pragma st classname istring ustring addrmode accmode, true)
  | ["section", classname, istring, ustring, accmode] =>
      (process_section_pragma st classname istring ustring "" accmode, true)
  | "section" :: _ =>
      (error st "ill-formed `section' pragma", true)
  | "use_section" :: classname :: identlist =>
      let st := if identlist.isEmpty then
        warning st "empty `use_section' pragma"
      else st
      (identlist.foldl (process_use_section_pragma · classname) st, true)
  | "use_section" :: _ =>
      (error st "ill-formed `use_section' pragma", true)
  | ["reserve_register", reg] =>
      (process_reserve_register_pragma st reg, true)
  | "reserve_register" :: _ =>
      (error st "ill-formed `reserve_register' pragma", true)
  | _ =>
      (st, false)

/-- Reset processor-dependent register reservations, matching OCaml `reset`.
    Section and atom state intentionally remain intact. -/
def reset (st : State) : State :=
  { st with reserved_registers := [] }

/-- The initial state corresponding to CompCert's `initialize` inputs. -/
def «initialize» : State := {}

/-! ## Focused checks -/

#guard isCIdent "foo_2"
#guard !isCIdent "2foo"
#guard !isCIdent "foo-bar"
#guard (process_pragma "section MYSEC .text .bss near-data WX" {}).2
#guard !(process_pragma "not_a_pragma" {}).2

private def validRegisterState : State :=
  (process_pragma "reserve_register rbx" {}).1

private def unknownRegisterState : State :=
  (process_pragma "reserve_register not-a-register" {}).1

private def callerSaveRegisterState : State :=
  (process_pragma "reserve_register RAX" {}).1

private def multipleRegisterState : State :=
  let st := (process_pragma "reserve_register rbx" {}).1
  (process_pragma "reserve_register R12" st).1

-- Register lookup is case-insensitive, but only callee-save registers can
-- become allocator reservations on the selected x86-64 ABI.
#guard validRegisterState.reserved_registers == [.BX]
#guard validRegisterState.messages.isEmpty
#guard unknownRegisterState.reserved_registers.isEmpty
#guard (messages_in_order unknownRegisterState).map (·.kind) == [.error]
#guard (messages_in_order unknownRegisterState).map (·.text) ==
  ["unknown register in `reserve_register' pragma"]
#guard callerSaveRegisterState.reserved_registers.isEmpty
#guard (messages_in_order callerSaveRegisterState).map (·.kind) == [.error]
#guard (messages_in_order callerSaveRegisterState).map (·.text) ==
  ["cannot reserve this register (not a callee-save)"]

-- Source pragmas accumulate exactly as upstream's consing ref does.  A
-- compilation-unit reset clears only those processor-dependent reservations.
#guard multipleRegisterState.reserved_registers == [.R12, .BX]
#guard (reset multipleRegisterState).reserved_registers.isEmpty

end LCC.Cfrontend.CPragmas
