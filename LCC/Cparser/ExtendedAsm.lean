/-
  LCC — Lean C Compiler
  Port of `cparser/ExtendedAsm.ml`.

  Extended GCC asm is lowered to the restricted form accepted by CompCert:
  at most one register output, register inputs, address-valued memory inputs,
  and compile-time integer constants substituted into the template.

  The OCaml implementation obtains target services from global modules.  This
  port keeps those services explicit in `target_hooks`; `x86_hooks` supplies
  the services already present in this tree and the x86 memory syntax used by
  `CBuiltins.asm_mem_argument`.
-/
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Cparser.Ceval
import LCC.Cparser.Env
import LCC.Cparser.Machine
import LCC.Cparser.Diagnostics
import LCC.X86.Machregsaux

namespace LCC.Cparser.ExtendedAsm

open LCC.C
open LCC.Cparser
open LCC.Cparser.Diagnostics

/-! ## Target-dependent services -/

/-- The target operations used by extended asm.

The register and scratch predicates are the two clobber-validation hooks.  The
memory formatter is separate because processor-dependent `CBuiltins` is not a
dependency of the C-parser layer. -/
structure target_hooks : Type where
  register_by_name : String → Bool
  is_scratch_register : String → Bool
  asm_mem_argument : String → String

/-- x86 services available in the current Lean tree. -/
def x86_hooks : target_hooks :=
  { register_by_name := fun name =>
      match LCC.Machregsaux.register_by_name name with
      | some _ => true
      | none => false
    is_scratch_register := LCC.Machregsaux.is_scratch_register
    asm_mem_argument := fun argument => s!"0({argument})" }

/-! ## Renaming of labeled and numbered operands -/

/-- A finite substitution table, with the newest binding taking precedence. -/
abbrev string_map : Type := List (String × String)

private def string_map_add (key value : String) (subst : string_map) : string_map :=
  (key, value) :: subst.filter (fun entry => entry.1 != key)

private def string_map_find (key : String) (subst : string_map) : Option String :=
  (subst.find? (fun entry => entry.1 == key)).map Prod.snd

/-- `name_of_label`: the textual GCC name of a numbered or named operand. -/
def name_of_label (lbl : Option String) (pos : Nat) (modifier : String := "") : String :=
  match lbl with
  | none => s!"%{modifier}{pos}"
  | some name => s!"%{modifier}[{name}]"

/-- Bind a register operand to its plain `%n` placeholder. -/
def set_label_reg (lbl : Option String) (pos pos' : Nat) (subst : string_map) : string_map :=
  string_map_add (name_of_label lbl pos) s!"%{pos'}" subst

/-- Bind the `Q` and `R` placeholders of a register pair. -/
def set_label_regpair (lbl : Option String) (pos pos' : Nat)
    (subst : string_map) : string_map :=
  string_map_add (name_of_label lbl pos (modifier := "R")) s!"%R{pos'}"
    (string_map_add (name_of_label lbl pos (modifier := "Q")) s!"%Q{pos'}" subst)

/-- Bind a memory operand using the default x86 memory syntax. -/
def set_label_mem (lbl : Option String) (pos pos' : Nat) (subst : string_map) : string_map :=
  string_map_add (name_of_label lbl pos) (x86_hooks.asm_mem_argument s!"%{pos'}") subst

private def set_label_mem_with_hooks (hooks : target_hooks) (lbl : Option String)
    (pos pos' : Nat) (subst : string_map) : string_map :=
  string_map_add (name_of_label lbl pos)
    (hooks.asm_mem_argument s!"%{pos'}") subst

/-- Bind an immediate operand to its decimal representation. -/
def set_label_const (lbl : Option String) (pos : Nat) (n : Int)
    (subst : string_map) : string_map :=
  string_map_add (name_of_label lbl pos) s!"{n}" subst

/-! ## Operand constraints -/

def is_reg_pair (env : Env.t) (ty : typ) : Bool :=
  match Cutil.unroll env ty with
  | .TInt ik _ => Cutil.sizeof_ikind ik > Machine.config.sizeof_intreg
  | _ => false

private def is_ascii_letter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/- `Str`'s `$` matches both the end of the string and the position before a
newline.  Therefore, after one required letter, the source regexps accept
either more letters, end of input, or a newline followed by arbitrary text. -/
private def ascii_letters_to_line_end : List Char → Bool
  | [] => true
  | '\n' :: _ => true
  | c :: rest => is_ascii_letter c && ascii_letters_to_line_end rest

private def is_valid_constraint_body : List Char → Bool
  | [] => false
  | c :: rest => is_ascii_letter c && ascii_letters_to_line_end rest

private def is_valid_input_constraint (constraint : String) : Bool :=
  is_valid_constraint_body constraint.toList

private def is_valid_output_constraint (constraint : String) : Bool :=
  match constraint.toList with
  | '=' :: rest => is_valid_constraint_body rest
  | _ => false

#guard is_valid_input_constraint "rm"
#guard is_valid_input_constraint "r\nignored"
#guard !is_valid_input_constraint "r ignored"
#guard is_valid_output_constraint "=m\nignored"
#guard !is_valid_output_constraint "=\nr"

/-! ## Input and output transformation -/

/-- Transform inputs using explicitly supplied target services. -/
def transf_inputs_with_hooks (hooks : target_hooks) (loc : location) (env : Env.t)
    (accu : List exp) (pos pos' : Nat) (subst : string_map) :
    List asm_operand → Diag (List exp × string_map)
  | [] => pure (accu.reverse, subst)
  | (lbl, constraint, e) :: inputs => do
      let valid := is_valid_input_constraint constraint
      if valid && constraint.contains 'r' then
        if is_reg_pair env e.etyp then
          transf_inputs_with_hooks hooks loc env (e :: accu) (pos + 1) (pos' + 1)
            (set_label_regpair lbl pos pos' subst) inputs
        else
          transf_inputs_with_hooks hooks loc env (e :: accu) (pos + 1) (pos' + 1)
            (set_label_reg lbl pos pos' subst) inputs
      else if valid && constraint.contains 'm' then
        transf_inputs_with_hooks hooks loc env (Cutil.eaddrof e :: accu)
          (pos + 1) (pos' + 1)
          (set_label_mem_with_hooks hooks lbl pos pos' subst) inputs
      else if valid && (constraint.contains 'i' || constraint.contains 'n') then
        let n ← match Ceval.integer_expr env e with
          | some value => pure value
          | none => do
              Diagnostics.error loc
                s!"asm argument of kind '{constraint}' is not a constant"
              pure 0
        transf_inputs_with_hooks hooks loc env accu (pos + 1) pos'
          (set_label_const lbl pos n subst) inputs
      else
        do
          Diagnostics.error loc
            s!"unsupported feature: asm argument of kind '{constraint}'"
          transf_inputs_with_hooks hooks loc env (e :: accu) (pos + 1) (pos' + 1)
            (set_label_reg lbl pos pos' subst) inputs

/-- Transform inputs with the default x86 target services. -/
def transf_inputs (loc : location) (env : Env.t) (accu : List exp)
    (pos pos' : Nat) (subst : string_map) (inputs : List asm_operand) :
    Diag (List exp × string_map) :=
  transf_inputs_with_hooks x86_hooks loc env accu pos pos' subst inputs

private def bind_outputs (pos : Nat) (subst : string_map) :
    List asm_operand → Option exp × List exp × string_map × Nat × Nat
  | [] => (none, [], subst, pos, pos)
  | (lbl, _, _) :: outputs =>
      bind_outputs (pos + 1) (set_label_reg lbl pos pos subst) outputs

/-- Transform outputs using explicitly supplied target services. -/
def transf_outputs_with_hooks (hooks : target_hooks) (loc : location) (env : Env.t)
    (outputs : List asm_operand) :
    Diag (Option exp × List exp × string_map × Nat × Nat) :=
  match outputs with
  | [] => pure (none, [], [], 0, 0)
  | [(lbl, constraint, e)] => do
      let valid := is_valid_output_constraint constraint
      if valid && constraint.contains 'r' then
        if is_reg_pair env e.etyp then
          pure (some e, [], set_label_regpair lbl 0 0 [], 1, 1)
        else
          pure (some e, [], set_label_reg lbl 0 0 [], 1, 1)
      else if valid && constraint.contains 'm' then
        pure (none, [Cutil.eaddrof e],
          set_label_mem_with_hooks hooks lbl 0 0 [], 1, 1)
      else
        do
          Diagnostics.error loc
            s!"unsupported feature: asm result of kind '{constraint}'"
          pure (none, [], set_label_reg lbl 0 0 [], 1, 1)
  | outputs => do
      Diagnostics.error loc "unsupported feature: asm statement with 2 or more outputs"
      pure (bind_outputs 0 [] outputs)

/-- Transform outputs with the default x86 target services. -/
def transf_outputs (loc : location) (env : Env.t) (outputs : List asm_operand) :
    Diag (Option exp × List exp × string_map × Nat × Nat) :=
  transf_outputs_with_hooks x86_hooks loc env outputs

/-! ## Clobbers -/

/-- Validate clobbers with explicit target hooks. -/
def check_clobbers_with_hooks (hooks : target_hooks) (loc : location)
    (clob : List String) : Diag Unit :=
  clob.foldr (fun name rest => do
    if (hooks.register_by_name name || hooks.is_scratch_register name ||
        name == "memory" || name == "cc") then
      pure ()
    else
      Diagnostics.error loc s!"unrecognized asm register clobber '{name}'"
    rest) (pure ())

/-- Validate clobbers with the default x86 target hooks. -/
def check_clobbers (loc : location) (clob : List String) : Diag Unit :=
  check_clobbers_with_hooks x86_hooks loc clob

/-! ## Placeholder parsing and substitution -/

private def is_ascii_digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def is_identifier_start (c : Char) : Bool :=
  is_ascii_letter c || c == '_'

private def is_identifier_char (c : Char) : Bool :=
  is_identifier_start c || is_ascii_digit c

private def take_digits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
      if is_ascii_digit c then
        let (digits, remainder) := take_digits rest
        (c :: digits, remainder)
      else
        ([], c :: rest)

private def take_identifier_tail : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
      if is_identifier_char c then
        let (tail, remainder) := take_identifier_tail rest
        (c :: tail, remainder)
      else
        ([], c :: rest)

private def parse_bracket_identifier : List Char →
    Option (List Char × List Char)
  | '[' :: c :: rest =>
      if is_identifier_start c then
        let (tail, remainder) := take_identifier_tail rest
        match remainder with
        | ']' :: after => some ('[' :: c :: tail ++ [']'], after)
        | _ => none
      else
        none
  | _ => none

private def parse_operand_suffix : List Char → Option (List Char × List Char)
  | chars =>
      let (digits, remainder) := take_digits chars
      if !digits.isEmpty then
        some (digits, remainder)
      else
        parse_bracket_identifier chars

private def parse_placeholder_after_percent : List Char →
    Option (String × List Char)
  | [] => none
  | '%' :: rest => some ("%%", rest)
  | modifier :: rest =>
      if modifier == 'Q' || modifier == 'R' then
        match parse_operand_suffix rest with
        | some (suffix, remainder) =>
            some (String.ofList ('%' :: modifier :: suffix), remainder)
        | none => none
      else
        match parse_operand_suffix (modifier :: rest) with
        | some (suffix, remainder) =>
            some (String.ofList ('%' :: suffix), remainder)
        | none => none

private def rename_placeholders_fuel : Nat → location → string_map →
    List Char → Diag (List Char)
  | 0, _, _, _ => pure []
  | _ + 1, _, _, [] => pure []
  | fuel + 1, loc, subst, '%' :: rest =>
      match parse_placeholder_after_percent rest with
      | some (placeholder, remainder) =>
          if placeholder == "%%" then do
            let tail ← rename_placeholders_fuel fuel loc subst remainder
            pure ('%' :: '%' :: tail)
          else
            match string_map_find placeholder subst with
            | some replacement => do
                let tail ← rename_placeholders_fuel fuel loc subst remainder
                pure (replacement.toList ++ tail)
            | none => do
                Diagnostics.error loc
                  s!"'{placeholder}' in asm text does not designate any operand"
                let tail ← rename_placeholders_fuel fuel loc subst remainder
                pure ("%<error>".toList ++ tail)
      | none =>
          do
          let tail ← rename_placeholders_fuel fuel loc subst rest
          pure ('%' :: tail)
  | fuel + 1, loc, subst, c :: rest =>
      do
      let tail ← rename_placeholders_fuel fuel loc subst rest
      pure (c :: tail)

/-- Replace `%n`, `%[name]`, `%Q...`, `%R...`, and preserve `%%`.

Malformed percent sequences are left unchanged, just as the OCaml regular
expression leaves text outside its match set unchanged. -/
def rename_placeholders (loc : location) (template : String) (subst : string_map) :
    Diag String := do
  let chars := template.toList
  let result ← rename_placeholders_fuel (chars.length + 1) loc subst chars
  pure (String.ofList result)

/-! ## Complete transformation -/

/-- Complete transformation with explicit target services. -/
def transf_asm_with_hooks (hooks : target_hooks) (loc : location) (env : Env.t)
    (template : String) (outputs inputs : List asm_operand)
    (clobbers : List String) : Diag (String × Option exp × List exp) := do
  let (outputs', inputs1, subst1, pos, pos') ←
    transf_outputs_with_hooks hooks loc env outputs
  let (inputs', subst) ←
    transf_inputs_with_hooks hooks loc env inputs1 pos pos' subst1 inputs
  check_clobbers_with_hooks hooks loc clobbers
  let template' ← rename_placeholders loc template subst
  pure (template', outputs', inputs')

/-- Complete transformation with the default x86 target services. -/
def transf_asm (loc : location) (env : Env.t) (template : String)
    (outputs inputs : List asm_operand) (clobbers : List String) :
    Diag (String × Option exp × List exp) :=
  transf_asm_with_hooks x86_hooks loc env template outputs inputs clobbers

end LCC.Cparser.ExtendedAsm
