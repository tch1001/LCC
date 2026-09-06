/-
  LCC — Lean C Compiler
  Port of `cparser/Env.ml`/`.mli` — the typing environment of the C
  elaborator.  UNVERIFIED GLUE (CompCert has it in OCaml too).

  Deviations from the OCaml original:
  - `exception Error of error` becomes the monad `Env.M α := Except error α`
    in which every `lookup_*`/`find_*` runs.  Callers that OCaml wrote as
    `try ... with Env.Error msg -> ...` pattern-match on the `Except`.
  - The global counter `gensym : int ref` (behind `fresh_ident` and
    `new_scope`) becomes the threaded state `Gensym`.  The functions that
    read or bump it are polymorphic in any monad `m` with
    `[MonadStateOf Gensym m]`, so a sibling monad stack that contains a
    `StateT Gensym _` layer (at any depth) uses them directly; pure
    variants (`Gensym.fresh`, `new_scope'`) are provided too.
  - `IdentMap` (a `StringMap` of `(ident * 'a) list`) is a `Std.TreeMap`
    keyed by name; it is persistent, which matters because environments
    are forked at every scope and the inner one discarded.
  - The `Init` module (`set_builtins` filling three global refs, read back
    by `initial`, `initial_identifiers`, `initial_declarations`,
    `is_builtin`) becomes a value: `set_builtins` returns an `Initial`
    record and the four readers take it as argument.
  - `Printexc.register_printer` has no counterpart (`error_message` is
    the printer).
-/
import Std.Data.TreeMap
import LCC.Cparser.C

namespace LCC.Cparser.Env

open LCC.C

/-! ## Errors -/

/-- OCaml `Env.error`. -/
inductive error : Type where
  | Unbound_identifier (name : String)
  /-- `Unbound_tag (name, kind)` with `kind` one of `"struct"`, `"union"`,
      `"enum"`. -/
  | Unbound_tag (name : String) (kind : String)
  /-- `Tag_mismatch (name, expected, actual)`. -/
  | Tag_mismatch (name : String) (expected : String) (actual : String)
  | Unbound_typedef (name : String)
  /-- `No_member (composite name, composite kind, member name)`. -/
  | No_member (compname : String) (compkind : String) (memname : String)
deriving Repr, DecidableEq, Inhabited

/-- OCaml `exception Error of error`, as the monad every environment
    lookup runs in. -/
abbrev M (α : Type) : Type := Except error α

/-- OCaml `Env.composite_tag_name` (error reporting helper). -/
def composite_tag_name (name : String) : String :=
  if name == "" then "<anonymous>" else name

/-- OCaml `Env.error_message`. -/
def error_message : error → String
  | .Unbound_identifier name =>
      s!"use of undeclared identifier '{name}'"
  | .Unbound_tag name kind =>
      s!"unbound {kind} '{composite_tag_name name}'"
  | .Tag_mismatch name expected actual =>
      s!"'{composite_tag_name name}' was declared as a {actual} but is used as a {expected}"
  | .Unbound_typedef name =>
      s!"unbound typedef '{name}'"
  | .No_member compname compkind memname =>
      s!"no member named '{memname}' in '{compkind} {composite_tag_name compname}'"

/-! ## Fresh identifiers (OCaml `gensym`) -/

/-- The former global `gensym : int ref`: `next` is the last stamp handed
    out (OCaml `!gensym`); the initial value is `0`. -/
structure Gensym : Type where
  next : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- Pure form of OCaml `Env.fresh_ident s`: `incr gensym` and build the
    identifier. -/
def Gensym.fresh (g : Gensym) (s : String) : ident × Gensym :=
  let n := g.next + 1
  ({ name := s, stamp := n }, { next := n })

/-- OCaml `Env.fresh_ident s`, in any monad carrying a `Gensym` state. -/
def fresh_ident {m : Type → Type} [Monad m] [MonadStateOf Gensym m] (s : String) : m ident :=
  modifyGetThe Gensym fun g => g.fresh s

/-! ## Maps over identifiers, accessible both by name or by name + stamp -/

/-- OCaml `Env.IdentMap.t`: for each source name, the list of bindings
    (most recent first). -/
abbrev IdentMap (α : Type) : Type := Std.TreeMap String (List (ident × α)) compare

namespace IdentMap

/-- OCaml `IdentMap.empty`. -/
def empty {α : Type} : IdentMap α := Std.TreeMap.empty

/-- OCaml `IdentMap.lookup s m`: search by name and return the topmost
    binding (`none` ↔ `Not_found`; the OCaml `assert false` on an empty
    binding list cannot occur since `add` only conses). -/
def lookup {α : Type} (s : String) (m : IdentMap α) : Option (ident × α) :=
  match m.get? s with
  | some (id_data :: _) => some id_data
  | _ => none

/-- OCaml `IdentMap.find id m`: search by identifier (name, then stamp)
    and return the associated binding. -/
def find {α : Type} (id : ident) (m : IdentMap α) : Option α :=
  match m.get? id.name with
  | none => none
  | some l => (l.find? fun (id', _) => id'.stamp == id.stamp).map (·.2)

/-- OCaml `IdentMap.add id data m`: insert by identifier (shadowing any
    binding of the same name). -/
def add {α : Type} (id : ident) (data : α) (m : IdentMap α) : IdentMap α :=
  let l := (m.get? id.name).getD []
  m.insert id.name ((id, data) :: l)

/-- OCaml `StringMap.mem s m` on the underlying map. -/
def mem {α : Type} (s : String) (m : IdentMap α) : Bool :=
  m.contains s

end IdentMap

/-! ## Infos stored in the environment -/

/-- OCaml `Env.composite_info`: infos associated with structs or unions. -/
structure composite_info : Type where
  ci_kind : struct_or_union
  /-- Members, in order. -/
  ci_members : List field
  /-- Alignment; `none` if incomplete. -/
  ci_alignof : Option Nat
  /-- Size; `none` if incomplete. -/
  ci_sizeof : Option Nat
  /-- Attributes, if any. -/
  ci_attr : attributes
deriving Repr, BEq, Inhabited

/-- OCaml `Env.ident_info`: infos associated with an ordinary identifier. -/
inductive ident_info : Type where
  | II_ident (sto : storage) (ty : typ)
  /-- Value of enumerator. -/
  | II_enum (v : Int)
deriving Repr, BEq, Inhabited

/-- OCaml `Env.typedef_info`. -/
abbrev typedef_info : Type := typ

/-- OCaml `Env.enum_info`. -/
structure enum_info : Type where
  /-- List of all members. -/
  ei_members : List enumerator
  /-- Attributes, if any. -/
  ei_attr : attributes
deriving Repr, BEq, Inhabited

/-! ## Environments -/

/-- OCaml `Env.t`. -/
structure t : Type where
  env_scope : Nat
  env_ident : IdentMap ident_info
  env_tag : IdentMap composite_info
  env_typedef : IdentMap typedef_info
  env_enum : IdentMap enum_info

/-- OCaml `Env.empty`. -/
def empty : t := {
  env_scope := 0
  env_ident := IdentMap.empty
  env_tag := IdentMap.empty
  env_typedef := IdentMap.empty
  env_enum := IdentMap.empty
}

instance : Inhabited t := ⟨empty⟩

/-- Pure form of OCaml `Env.new_scope env`: the new scope starts at the
    next stamp to be allocated (`!gensym + 1`). -/
def new_scope' (g : Gensym) (env : t) : t :=
  { env with env_scope := g.next + 1 }

/-- OCaml `Env.new_scope env`: enter a new scope. -/
def new_scope {m : Type → Type} [Monad m] [MonadStateOf Gensym m] (env : t) : m t := do
  return new_scope' (← getThe Gensym) env

/-- OCaml `Env.in_current_scope env id`. -/
def in_current_scope (env : t) (id : ident) : Bool :=
  id.stamp >= env.env_scope

/-! ## Looking up things by source name -/

/-- OCaml `Env.lookup_ident`. -/
def lookup_ident (env : t) (s : String) : M (ident × ident_info) :=
  match IdentMap.lookup s env.env_ident with
  | some r => .ok r
  | none => .error (.Unbound_identifier s)

/-- OCaml `Env.lookup_struct`. -/
def lookup_struct (env : t) (s : String) : M (ident × composite_info) :=
  match IdentMap.lookup s env.env_tag with
  | some (id, ci) =>
      if ci.ci_kind != .Struct then .error (.Tag_mismatch s "struct" "union")
      else .ok (id, ci)
  | none => .error (.Unbound_tag s "struct")

/-- OCaml `Env.lookup_union`. -/
def lookup_union (env : t) (s : String) : M (ident × composite_info) :=
  match IdentMap.lookup s env.env_tag with
  | some (id, ci) =>
      if ci.ci_kind != .Union then .error (.Tag_mismatch s "union" "struct")
      else .ok (id, ci)
  | none => .error (.Unbound_tag s "union")

/-- OCaml `Env.lookup_composite`. -/
def lookup_composite (env : t) (s : String) : Option (ident × composite_info) :=
  IdentMap.lookup s env.env_tag

/-- OCaml `Env.lookup_typedef`. -/
def lookup_typedef (env : t) (s : String) : M (ident × typedef_info) :=
  match IdentMap.lookup s env.env_typedef with
  | some r => .ok r
  | none => .error (.Unbound_typedef s)

/-- OCaml `Env.lookup_enum`. -/
def lookup_enum (env : t) (s : String) : M (ident × enum_info) :=
  match IdentMap.lookup s env.env_enum with
  | some r => .ok r
  | none => .error (.Unbound_tag s "enum")

/-- OCaml `Env.ident_is_bound`: is a source name bound? -/
def ident_is_bound (env : t) (s : String) : Bool :=
  IdentMap.mem s env.env_ident

/-! ## Finding things by translated identifier -/

/-- OCaml `Env.find_ident`. -/
def find_ident (env : t) (id : ident) : M ident_info :=
  match IdentMap.find id env.env_ident with
  | some r => .ok r
  | none => .error (.Unbound_identifier id.name)

/-- OCaml `Env.find_struct`. -/
def find_struct (env : t) (id : ident) : M composite_info :=
  match IdentMap.find id env.env_tag with
  | some ci =>
      if ci.ci_kind != .Struct then .error (.Tag_mismatch id.name "struct" "union")
      else .ok ci
  | none => .error (.Unbound_tag id.name "struct")

/-- OCaml `Env.find_union`. -/
def find_union (env : t) (id : ident) : M composite_info :=
  match IdentMap.find id env.env_tag with
  | some ci =>
      if ci.ci_kind != .Union then .error (.Tag_mismatch id.name "union" "struct")
      else .ok ci
  | none => .error (.Unbound_tag id.name "union")

/-- OCaml `Env.tag_id`: the tag of a struct/union type (`none` where OCaml
    has `assert false`: the elaborator checks it beforehand). -/
def tag_id : typ → Option ident
  | .TStruct id _ => some id
  | .TUnion id _ => some id
  | _ => none

/-!
  `find_member` follows anonymous struct/union members.  The C type
  checker guarantees that this graph is finite for a well-formed
  environment, but the recursive shape is not structurally recursive in
  Lean: an anonymous member jumps from one member list to another through
  `env_tag`.  Keep the executable search total by supplying a conservative
  bound containing every member slot stored in the environment.  On an
  ill-formed cyclic environment the bounded search returns `none`, which is
  the same observable result as a failed lookup and avoids an unchecked
  recursion assumption.
-/
private def member_search_fuel (env : t) (members : List field) : Nat :=
  let tagged_members := env.env_tag.toList.foldl
    (fun n (_, bindings) =>
      n + bindings.foldl (fun n (_, ci) => n + ci.ci_members.length + 1) 0)
    0
  members.length + tagged_members + 1

mutual

/-- Fuel-bounded inner `member` search corresponding to OCaml's
    `Env.find_member`. -/
private def find_member_in (fuel : Nat) (env : t) (m : String) (acc : List field) :
    List field → Option (List field)
  | [] => none
  | f :: rest =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          if f.fld_name == m then some (f :: acc)
          else if f.fld_anonymous then
            match find_member_tag fuel env m acc f with
            | some r => some r
            | none => find_member_in fuel env m acc rest
          else find_member_in fuel env m acc rest

/-- Fuel-bounded inner `tag` search corresponding to the anonymous-member
    descent in OCaml's `Env.find_member`. -/
private def find_member_tag (fuel : Nat) (env : t) (m : String) (acc : List field)
    (fld : field) : Option (List field) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match tag_id fld.fld_typ with
      | none => none
      | some id =>
          match IdentMap.find id env.env_tag with
          | none => none
          | some ci => find_member_in fuel env m (fld :: acc) ci.ci_members

end

/-- OCaml `Env.find_member env ci m`: find member `m` in the member list
    `ci`, looking through anonymous struct/union members.  Returns the
    access path, innermost field first (as OCaml: `f :: acc`), or `none`
    (OCaml `Not_found`). -/
def find_member (env : t) (ci : List field) (m : String) : Option (List field) :=
  find_member_in (member_search_fuel env ci) env m [] ci

/-- OCaml `Env.find_struct_member env (id, m)`. -/
def find_struct_member (env : t) (id : ident) (m : String) : M (List field) :=
  match find_struct env id with
  | .ok ci =>
      match find_member env ci.ci_members m with
      | some r => .ok r
      | none => .error (.No_member id.name "struct" m)
  | .error e => .error e

/-- OCaml `Env.find_union_member env (id, m)`. -/
def find_union_member (env : t) (id : ident) (m : String) : M (List field) :=
  match find_union env id with
  | .ok ci =>
      match find_member env ci.ci_members m with
      | some r => .ok r
      | none => .error (.No_member id.name "union" m)
  | .error e => .error e

/-- OCaml `Env.find_typedef`. -/
def find_typedef (env : t) (id : ident) : M typedef_info :=
  match IdentMap.find id env.env_typedef with
  | some r => .ok r
  | none => .error (.Unbound_typedef id.name)

/-- OCaml `Env.find_enum`. -/
def find_enum (env : t) (id : ident) : M enum_info :=
  match IdentMap.find id env.env_enum with
  | some r => .ok r
  | none => .error (.Unbound_tag id.name "enum")

/-! ## Inserting things by translated name -/

/-- OCaml `Env.add_ident`. -/
def add_ident (env : t) (id : ident) (sto : storage) (ty : typ) : t :=
  { env with env_ident := IdentMap.add id (.II_ident sto ty) env.env_ident }

/-- OCaml `Env.add_composite`. -/
def add_composite (env : t) (id : ident) (ci : composite_info) : t :=
  { env with env_tag := IdentMap.add id ci env.env_tag }

/-- OCaml `Env.add_typedef`. -/
def add_typedef (env : t) (id : ident) (info : typedef_info) : t :=
  { env with env_typedef := IdentMap.add id info env.env_typedef }

/-- OCaml `Env.add_enum`: add the enum and all its enumerators. -/
def add_enum (env : t) (id : ident) (info : enum_info) : t :=
  let add_enum_item (env : t) (item : enumerator) : t :=
    let (id, v, _) := item
    { env with env_ident := IdentMap.add id (.II_enum v) env.env_ident }
  info.ei_members.foldl add_enum_item
    { env with env_enum := IdentMap.add id info env.env_enum }

/-- OCaml `Env.add_types env_old env_new`: the types of `env_new` with the
    identifiers and scope of `env_old`. -/
def add_types (env_old env_new : t) : t :=
  { env_new with env_ident := env_old.env_ident, env_scope := env_old.env_scope }

/-! ## Inserting things by source name, with generation of a translated name -/

section
variable {m : Type → Type} [Monad m] [MonadStateOf Gensym m]

/-- OCaml `Env.enter_ident`. -/
def enter_ident (env : t) (s : String) (sto : storage) (ty : typ) : m (ident × t) := do
  let id ← fresh_ident s
  return (id, add_ident env id sto ty)

/-- OCaml `Env.enter_composite`. -/
def enter_composite (env : t) (s : String) (ci : composite_info) : m (ident × t) := do
  let id ← fresh_ident s
  return (id, add_composite env id ci)

/-- OCaml `Env.enter_enum_item`. -/
def enter_enum_item (env : t) (s : String) (v : Int) : m (ident × t) := do
  let id ← fresh_ident s
  return (id, { env with env_ident := IdentMap.add id (.II_enum v) env.env_ident })

/-- OCaml `Env.enter_typedef`. -/
def enter_typedef (env : t) (s : String) (info : typedef_info) : m (ident × t) := do
  let id ← fresh_ident s
  return (id, add_typedef env id info)

/-- OCaml `Env.enter_enum` (does not enter the enumerators; compare
    `add_enum`). -/
def enter_enum (env : t) (s : String) (info : enum_info) : m (ident × t) := do
  let id ← fresh_ident s
  return (id, { env with env_enum := IdentMap.add id info env.env_enum })

end

/-! ## Initial environment describing the built-in types and functions -/

/-- The three refs of OCaml's `Env.Init` module, as a value produced by
    `set_builtins`. -/
structure Initial : Type where
  /-- OCaml `Init.env`. -/
  env : t := empty
  /-- OCaml `Init.idents` (most recent first, as in OCaml). -/
  idents : List ident := []
  /-- OCaml `Init.decls` (most recent first; `initial_declarations`
      reverses). -/
  decls : List globdecl := []

instance : Inhabited Initial := ⟨{}⟩

/-- OCaml `Init.no_loc`. -/
def Initial.no_loc : location := ("", -1)

section
variable {m : Type → Type} [Monad m] [MonadStateOf Gensym m]

/-- OCaml `Init.add_typedef`. -/
def Initial.add_typedef (i : Initial) (s : String) (ty : typ) : m Initial := do
  let (id, env') ← enter_typedef i.env s ty
  return { env := env', idents := id :: i.idents,
           decls := { gdesc := .Gtypedef id ty, gloc := Initial.no_loc } :: i.decls }

/-- OCaml `Init.add_function`. -/
def Initial.add_function (i : Initial) (s : String) (res : typ) (args : List typ)
    (va : Bool) : m Initial := do
  let params ← args.mapM fun ty => do return ((← fresh_ident ""), ty)
  let ty : typ := .TFun res (some params) va []
  let (id, env') ← enter_ident i.env s .Storage_extern ty
  return { env := env', idents := id :: i.idents,
           decls := { gdesc := .Gdecl (.mk .Storage_extern id ty none), gloc := Initial.no_loc }
                    :: i.decls }

/-- OCaml `Env.set_builtins blt`: build the initial environment from the
    builtin typedefs and functions (consuming fresh stamps). -/
def set_builtins (blt : builtins) : m Initial := do
  let mut i : Initial := {}
  for (s, ty) in blt.builtin_typedefs do
    i ← i.add_typedef s ty
  for (s, (res, args, va)) in blt.builtin_functions do
    i ← i.add_function s res args va
  return i

end

/-- OCaml `Env.initial ()`. -/
def initial (i : Initial) : t := i.env

/-- OCaml `Env.initial_identifiers ()`. -/
def initial_identifiers (i : Initial) : List ident := i.idents

/-- OCaml `Env.initial_declarations ()`. -/
def initial_declarations (i : Initial) : List globdecl := i.decls.reverse

/-- OCaml `Env.is_builtin name`. -/
def is_builtin (i : Initial) (name : String) : Bool :=
  ident_is_bound i.env name

end LCC.Cparser.Env
