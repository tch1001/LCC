/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Inliningaux.ml` and `backend/Inliningaux.mli`.

  The OCaml implementation reads mutable command-line flags and the mutable
  `C2C.decl_atom` table.  Lean makes both dependencies explicit in
  `inlining_config`, so the analysis and heuristic remain total and easy to
  reason about.
-/
import LCC.Backend.Inlining
import LCC.Backend.RTL
import LCC.Common.Sections
import LCC.Driver.Clflags
import LCC.Lib.FSetAVLplus

namespace LCC
namespace Inliningaux

open RTL

/-! ## The positive finite set used by the OCaml implementation -/

namespace PSet

/-- Lean counterpart of `FSetAVL.Make(OrderedPositive)`. -/
abbrev t := FSetAVLplus.t Pos

/-- `PSet.empty`. -/
abbrev empty : t := FSetAVLplus.empty

/-- `PSet.mem`. -/
abbrev mem (id : Ident) (s : t) : Bool := FSetAVLplus.mem id s

/-- `PSet.add`. -/
abbrev add (id : Ident) (s : t) : t := FSetAVLplus.add id s

end PSet

/-! ## Explicit inputs formerly held in OCaml mutable state -/

/--
  Configuration read by `inlining_analysis` and `should_inline`.

  `flags` supplies the two `Clflags` options used by the OCaml source.
  `atoms` is the explicit Lean representation of `C2C.decl_atom`; its
  queries are performed through `LCC.C2C.atom_is_static` and
  `LCC.C2C.atom_inline`.
-/
structure inlining_config : Type where
  flags : Clflags := {}
  atoms : C2C.AtomTable := C2C.emptyAtoms

/-- Configuration using CompCert/LCC's initial command-line flags and no atom
    declarations. -/
def default_config : inlining_config := {}

/-! ## Information gathered by the analysis -/

/--
  `Inliningaux.inlining_info`.

  `call_cnt` counts direct calls to functions by identifier.  `addr_taken`
  records globals whose addresses occur in RTL operations, builtins, or
  global-variable initializers.
-/
structure inlining_info : Type where
  call_cnt : PTree.t Nat
  addr_taken : PSet.t

/-- `Inliningaux.empty_inlining_info`. -/
def empty_inlining_info : inlining_info :=
  { call_cnt := PTree.empty Nat
    addr_taken := PSet.empty }

/-- `Inliningaux.call_count`. -/
def call_count (id : Ident) (io : inlining_info) : Nat :=
  match PTree.get id io.call_cnt with
  | some count => count
  | none => 0

/-- `Inliningaux.called`. -/
def called (id : Ident) (io : inlining_info) : inlining_info :=
  { io with call_cnt := PTree.set id (call_count id io + 1) io.call_cnt }

/-- `Inliningaux.address_taken`. -/
def address_taken (id : Ident) (io : inlining_info) : Bool :=
  PSet.mem id io.addr_taken

/-- Add every identifier in `ids` to the address-taken set. -/
def used_id : inlining_info → List Ident → inlining_info
  | io, [] => io
  | io, id :: ids => used_id { io with addr_taken := PSet.add id io.addr_taken } ids

/-- `Inliningaux.used_in_globvar`. -/
def used_in_globvar (io : inlining_info) (gv : Globvar Unit) : inlining_info :=
  let used_in_init_data : inlining_info → InitData → inlining_info
    | io, .Init_addrof id _ => used_id io [id]
    | io, _ => io
  gv.gvar_init.foldl used_in_init_data io

/--
  Analyze the instructions of one internal function.

  The function identifier is retained as an argument to match the OCaml API;
  the source heuristic does not use it.
-/
def fun_inline_analysis (_id : Ident) (io : inlining_info) (fn : Function) :
    inlining_info :=
  let inst : inlining_info → node → Instruction → inlining_info :=
    fun io _nid instruction =>
      match instruction with
      | .Iop op _args _dest _succ => used_id io (globals_operation op)
      | .Iload _chunk addr _args _dest _succ =>
          used_id io (globals_addressing addr)
      | .Istore _chunk addr _args _src _succ =>
          used_id io (globals_addressing addr)
      | .Ibuiltin _ef args _dest _succ =>
          used_id io (globals_of_builtin_args args)
      | .Icall _sig (.inr cid) _args _dest _succ => called cid io
      | .Itailcall _sig (.inr cid) _args => called cid io
      | _ => io
  PTree.fold inst fn.fn_code io

/-! ## Whole-program analysis -/

/-- `Inliningaux.inlining_analysis`.

  When either inlining flag is disabled, the OCaml source returns the empty
  information record without traversing the program.
-/
def inlining_analysis (cfg : inlining_config) (p : program) : inlining_info :=
  if cfg.flags.option_finline && cfg.flags.option_finline_functions_called_once then
    p.prog_defs.foldl
      (fun io idg =>
        match idg with
        | (fid, .Gfun (.Internal f)) => fun_inline_analysis fid io f
        | (_, .Gvar gv) => used_in_globvar io gv
        | (_, _) => io)
      empty_inlining_info
  else
    empty_inlining_info

/-! ## Inlining heuristic -/

/-- `Inliningaux.static_called_once`. -/
def static_called_once (cfg : inlining_config) (id : Ident)
    (io : inlining_info) : Bool :=
  if cfg.flags.option_finline_functions_called_once then
    C2C.atom_is_static cfg.atoms id &&
      call_count id io ≤ 1 && !(address_taken id io)
  else
    false

/-- `Inliningaux.should_inline`.

  The function argument is present for the CompCert interface and is not used
  by this heuristic, exactly as in the OCaml implementation.
-/
def should_inline (cfg : inlining_config) (io : inlining_info)
    (id : Ident) (_f : Function) : Bool :=
  if cfg.flags.option_finline then
    match C2C.atom_inline cfg.atoms id with
    | .Inline => true
    | .Noinline => false
    | .No_specifier => static_called_once cfg id io
  else
    false

/-! ## The `Inlining` oracle

  `extraction/extraction.v` binds the three `Inlining.v` parameters to this
  module:

  ```
  Extract Inlined Constant Inlining.should_inline => "Inliningaux.should_inline".
  Extract Inlined Constant Inlining.inlining_info => "Inliningaux.inlining_info".
  Extract Inlined Constant Inlining.inlining_analysis => "Inliningaux.inlining_analysis".
  ```

  In OCaml the analysis and the heuristic read the mutable `Clflags` refs and
  the mutable `C2C.decl_atom` table; here they read an explicit
  `inlining_config`, so the oracle is built from one. -/

/-- CompCert's `Inliningaux` analysis and heuristic as an
    `Inlining.InliningOracle`, for the given configuration (command-line
    flags and `C2C.decl_atom` contents). -/
@[reducible] def mkInliningOracle (cfg : inlining_config) : Inlining.InliningOracle where
  Info := inlining_info
  analyze := inlining_analysis cfg
  shouldInline := should_inline cfg

/-- The oracle used when no configuration is supplied: CompCert's initial
    flag values (`-finline`, `-finline-functions-called-once` both on) and an
    empty `C2C.decl_atom`, i.e. no `inline`/`noinline` specifier and no
    `static` function is known.  The driver builds its own oracle with
    `mkInliningOracle` once `C2C` has run. -/
instance instInliningOracle : Inlining.InliningOracle :=
  mkInliningOracle default_config

end Inliningaux
end LCC
