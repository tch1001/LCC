/-
  LCC — Lean C Compiler
  Port of `cparser/Rename.ml`/`.mli` — alpha-renaming of the elaborated C
  intermediate representation.

  The OCaml implementation uses persistent maps plus a global list of
  builtin identifiers.  Lean keeps the maps and builtin set explicit.  The
  source-compatible `program` entry point uses an empty `Env.Initial`; the
  `programWithInitial` entry point is provided for the eventual driver, which
  owns the actual builtin environment.
-/
import Std.Data.TreeMap
import LCC.Cparser.C
import LCC.Cparser.Cutil
import LCC.Cparser.Env

namespace LCC.Cparser.Rename

open LCC.C
open LCC.Cparser

private abbrev StringMap := Std.TreeMap String ident compare

private structure rename_env : Type where
  re_id : Cutil.IdentMap ident
  re_public : StringMap
  re_used : List String

private def empty_env : rename_env :=
  { re_id := Cutil.IdentMap.empty
    re_public := Std.TreeMap.empty
    re_used := [] }

private def string_mem (s : String) (xs : List String) : Bool :=
  xs.any (fun x => x == s)

private def enter_public (env : rename_env) (id : ident) : rename_env :=
  match env.re_public.get? id.name with
  | some id' => { env with re_id := Cutil.IdentMap.add id id' env.re_id }
  | none =>
      { re_id := Cutil.IdentMap.add id id env.re_id
        re_public := env.re_public.insert id.name id
        re_used := id.name :: env.re_used }

private def fresh_name (base : String) (used : List String) : String :=
  if !string_mem base used then base
  else
    let candidates :=
      (List.range (used.length + 1)).map (fun n => s!"{base}__{n + 1}")
    (candidates.find? (fun s => !string_mem s used)).getD
      s!"{base}__{used.length + 1}"

private def rename_id (env : rename_env) (id : ident) : ident × rename_env :=
  match Cutil.IdentMap.find id env.re_id with
  | some id' => (id', env)
  | none =>
      let base := if id.name == "" then s!"_{id.stamp}" else id.name
      let name := fresh_name base env.re_used
      let id' := { name := name, stamp := id.stamp }
      (id', { re_id := Cutil.IdentMap.add id id' env.re_id
              re_public := env.re_public
              re_used := name :: env.re_used })

private def lookup_id (env : rename_env) (id : ident) : ident :=
  (Cutil.IdentMap.find id env.re_id).getD id

mutual

  private def params_fuel : Nat → rename_env → List (ident × typ) →
      List (ident × typ) × rename_env
    | 0, env, ps => (ps, env)
    | fuel + 1, env, [] => ([], env)
    | fuel + 1, env, (id, ty) :: ps =>
        let (id', env') :=
          if id.name == "" then (id, env) else rename_id env id
        let head := (id', typ_fuel fuel env' ty)
        let (tail, env'') := params_fuel fuel env' ps
        (head :: tail, env'')

  private def decls_fuel : Nat → rename_env → List decl → List decl × rename_env
    | 0, env, ds => (ds, env)
    | fuel + 1, env, [] => ([], env)
    | fuel + 1, env, d :: ds =>
        let (d', env') := decl_fuel fuel env d
        let (ds', env'') := decls_fuel fuel env' ds
        (d' :: ds', env'')

  private def stmts_fuel : Nat → rename_env → List stmt → List stmt × rename_env
    | 0, env, ss => (ss, env)
    | fuel + 1, env, [] => ([], env)
    | fuel + 1, env, s :: ss =>
        let (s', env') := stmt_or_decl_fuel fuel env s
        let (ss', env'') := stmts_fuel fuel env' ss
        (s' :: ss', env'')

  private def enumers_fuel : Nat → rename_env → List enumerator →
      List enumerator × rename_env
    | 0, env, es => (es, env)
    | fuel + 1, env, [] => ([], env)
    | fuel + 1, env, (id, v, oe) :: es =>
        let (id', env') := rename_id env id
        let head := (id', v, optexp_fuel fuel env' oe)
        let (tail, env'') := enumers_fuel fuel env' es
        (head :: tail, env'')

  private def globdecls_fuel : Nat → rename_env → List globdecl →
      List globdecl × rename_env
    | 0, env, gs => (gs, env)
    | fuel + 1, env, [] => ([], env)
    | fuel + 1, env, g :: gs =>
        let (g', env') := globdecl_fuel fuel env g
        let (gs', env'') := globdecls_fuel fuel env' gs
        (g' :: gs', env'')

  private def typ_fuel : Nat → rename_env → typ → typ
    | 0, _, ty => ty
    | fuel + 1, env, .TPtr ty a => .TPtr (typ_fuel fuel env ty) a
    | fuel + 1, env, .TArray ty sz a => .TArray (typ_fuel fuel env ty) sz a
    | fuel + 1, env, .TFun res none va a =>
        .TFun (typ_fuel fuel env res) none va a
    | fuel + 1, env, .TFun res (some ps) va a =>
        let (ps', _) := params_fuel fuel env ps
        .TFun (typ_fuel fuel env res) (some ps') va a
    | fuel + 1, env, .TNamed id a => .TNamed (lookup_id env id) a
    | fuel + 1, env, .TStruct id a => .TStruct (lookup_id env id) a
    | fuel + 1, env, .TUnion id a => .TUnion (lookup_id env id) a
    | fuel + 1, env, .TEnum id a => .TEnum (lookup_id env id) a
    | _, _, ty => ty

  private def field_fuel : Nat → rename_env → field → field
    | 0, _, f => f
    | fuel + 1, env, f =>
        { fld_name := f.fld_name
          fld_typ := typ_fuel fuel env f.fld_typ
          fld_bitfield := f.fld_bitfield
          fld_anonymous := f.fld_anonymous }

  private def constant_fuel (_fuel : Nat) (env : rename_env) : constant → constant
    | .CEnum id v => .CEnum (lookup_id env id) v
    | c => c

  private def exp_fuel : Nat → rename_env → exp → exp
    | 0, _, e => e
    | fuel + 1, env, .mk d ty =>
        .mk (exp_desc_fuel fuel env d) (typ_fuel fuel env ty)

  private def exp_desc_fuel : Nat → rename_env → exp_desc → exp_desc
    | 0, _, d => d
    | fuel + 1, env, .EConst c => .EConst (constant_fuel fuel env c)
    | fuel + 1, env, .ESizeof ty => .ESizeof (typ_fuel fuel env ty)
    | fuel + 1, env, .EAlignof ty => .EAlignof (typ_fuel fuel env ty)
    | fuel + 1, env, .EVar id => .EVar (lookup_id env id)
    | fuel + 1, env, .EUnop op e => .EUnop op (exp_fuel fuel env e)
    | fuel + 1, env, .EBinop op e1 e2 ty =>
        .EBinop op (exp_fuel fuel env e1) (exp_fuel fuel env e2)
          (typ_fuel fuel env ty)
    | fuel + 1, env, .EConditional c e1 e2 =>
        .EConditional (exp_fuel fuel env c) (exp_fuel fuel env e1)
          (exp_fuel fuel env e2)
    | fuel + 1, env, .ECast ty e => .ECast (typ_fuel fuel env ty) (exp_fuel fuel env e)
    | fuel + 1, env, .ECompound ty i =>
        .ECompound (typ_fuel fuel env ty) (init_fuel fuel env i)
    | fuel + 1, env, .ECall fn args =>
        .ECall (exp_fuel fuel env fn) (args.map (exp_fuel fuel env))

  private def init_fuel : Nat → rename_env → init → init
    | 0, _, i => i
    | fuel + 1, env, .Init_single e => .Init_single (exp_fuel fuel env e)
    | fuel + 1, env, .Init_array il => .Init_array (il.map (init_fuel fuel env))
    | fuel + 1, env, .Init_struct id fields =>
        .Init_struct (lookup_id env id)
          (fields.map (fun (f, i) => (field_fuel fuel env f, init_fuel fuel env i)))
    | fuel + 1, env, .Init_union id f i =>
        .Init_union (lookup_id env id) (field_fuel fuel env f) (init_fuel fuel env i)

  private def optexp_fuel : Nat → rename_env → Option exp → Option exp
    | 0, _, oe => oe
    | fuel + 1, env, none => none
    | fuel + 1, env, some e => some (exp_fuel fuel env e)

  private def decl_fuel : Nat → rename_env → decl → decl × rename_env
    | 0, env, d => (d, env)
    | fuel + 1, env, .mk sto id ty oi =>
        let (id', env') := rename_id env id
        (.mk sto id' (typ_fuel fuel env' ty) (optexp_init fuel env' oi), env')

  private def optexp_init : Nat → rename_env → Option init → Option init
    | 0, _, oi => oi
    | fuel + 1, env, none => none
    | fuel + 1, env, some i => some (init_fuel fuel env i)

  private def asm_operand_fuel : Nat → rename_env → asm_operand → asm_operand
    | 0, _, a => a
    | fuel + 1, env, (lbl, cstr, e) => (lbl, cstr, exp_fuel fuel env e)

  private def stmt_fuel : Nat → rename_env → stmt → stmt
    | 0, _, s => s
    | fuel + 1, env, .mk d loc => .mk (stmt_desc_fuel fuel env d) loc

  private def stmt_desc_fuel : Nat → rename_env → stmt_desc → stmt_desc
    | 0, _, d => d
    | fuel + 1, env, .Sskip => .Sskip
    | fuel + 1, env, .Sdo e => .Sdo (exp_fuel fuel env e)
    | fuel + 1, env, .Sseq s1 s2 => .Sseq (stmt_fuel fuel env s1) (stmt_fuel fuel env s2)
    | fuel + 1, env, .Sif c s1 s2 =>
        .Sif (exp_fuel fuel env c) (stmt_fuel fuel env s1) (stmt_fuel fuel env s2)
    | fuel + 1, env, .Swhile c body => .Swhile (exp_fuel fuel env c) (stmt_fuel fuel env body)
    | fuel + 1, env, .Sdowhile body c => .Sdowhile (stmt_fuel fuel env body) (exp_fuel fuel env c)
    | fuel + 1, env, .Sfor init c next body =>
        .Sfor (stmt_fuel fuel env init) (exp_fuel fuel env c)
          (stmt_fuel fuel env next) (stmt_fuel fuel env body)
    | fuel + 1, _, .Sbreak => .Sbreak
    | fuel + 1, _, .Scontinue => .Scontinue
    | fuel + 1, env, .Sswitch e body => .Sswitch (exp_fuel fuel env e) (stmt_fuel fuel env body)
    | fuel + 1, env, .Slabeled lbl body => .Slabeled (slabel_fuel fuel env lbl) (stmt_fuel fuel env body)
    | fuel + 1, _, .Sgoto lbl => .Sgoto lbl
    | fuel + 1, env, .Sreturn oe => .Sreturn (optexp_fuel fuel env oe)
    | fuel + 1, env, .Sblock sl =>
        let (sl', _) := stmts_fuel fuel env sl
        .Sblock sl'
    | fuel + 1, env, .Sdecl d =>
        let (d', _) := decl_fuel fuel env d
        .Sdecl d'
    | fuel + 1, env, .Sasm attrs txt outputs inputs flags =>
        .Sasm attrs txt (outputs.map (asm_operand_fuel fuel env))
          (inputs.map (asm_operand_fuel fuel env)) flags

  private def stmt_or_decl_fuel : Nat → rename_env → stmt → stmt × rename_env
    | 0, env, s => (s, env)
    | fuel + 1, env, s =>
        match s.sdesc with
        | .Sdecl d =>
            let (d', env') := decl_fuel fuel env d
            (.mk (.Sdecl d') s.sloc, env')
        | _ => (stmt_fuel fuel env s, env)

  private def slabel_fuel : Nat → rename_env → slabel → slabel
    | 0, _, l => l
    | fuel + 1, env, .Scase e n => .Scase (exp_fuel fuel env e) n
    | _, _, l => l

  private def fundef_fuel : Nat → rename_env → fundef → fundef × rename_env
    | 0, env, f => (f, env)
    | fuel + 1, env, f =>
        let (name', env0) := rename_id env f.fd_name
        let (params', env1) := params_fuel fuel env0 f.fd_params
        let (locals', env2) := decls_fuel fuel env1 f.fd_locals
        ({ fd_storage := f.fd_storage
           fd_inline := f.fd_inline
           fd_name := name'
           fd_attrib := f.fd_attrib
           fd_ret := typ_fuel fuel env0 f.fd_ret
           fd_params := params'
           fd_vararg := f.fd_vararg
           fd_locals := locals'
           fd_body := stmt_fuel fuel env2 f.fd_body }, env0)

  private def globdecl_fuel : Nat → rename_env → globdecl → globdecl × rename_env
    | 0, env, g => (g, env)
    | fuel + 1, env, g =>
        let (d', env') := globdecl_desc_fuel fuel env g.gdesc
        ({ g with gdesc := d' }, env')

  private def globdecl_desc_fuel : Nat → rename_env → globdecl_desc →
      globdecl_desc × rename_env
    | 0, env, d => (d, env)
    | fuel + 1, env, .Gdecl d =>
        let (d', env') := decl_fuel fuel env d
        (.Gdecl d', env')
    | fuel + 1, env, .Gfundef f =>
        let (f', env') := fundef_fuel fuel env f
        (.Gfundef f', env')
    | fuel + 1, env, .Gcompositedecl su id attrs =>
        let (id', env') := rename_id env id
        (.Gcompositedecl su id' attrs, env')
    | fuel + 1, env, .Gcompositedef su id attrs fields =>
        (.Gcompositedef su (lookup_id env id) attrs
          (fields.map (field_fuel fuel env)), env)
    | fuel + 1, env, .Gtypedef id ty =>
        let (id', env') := rename_id env id
        (.Gtypedef id' (typ_fuel fuel env' ty), env')
    | fuel + 1, env, .Genumdef id attrs items =>
        let (id', env') := rename_id env id
        let (items', env'') := enumers_fuel fuel env' items
        (.Genumdef id' attrs items', env'')
    | fuel + 1, env, .Gpragma s => (.Gpragma s, env)

end

private def reserve_public_one (env : rename_env) (g : globdecl) : rename_env :=
  match g.gdesc with
  | .Gdecl d =>
      match d.sto with
      | .Storage_default | .Storage_extern => enter_public env d.id
      | _ => env
  | .Gfundef f =>
      match f.fd_storage with
      | .Storage_default | .Storage_extern => enter_public env f.fd_name
      | _ => env
  | _ => env

private def reserve_public (env : rename_env) : List globdecl → rename_env
  | [] => env
  | g :: gs => reserve_public (reserve_public_one env g) gs

private def reserve_builtins (initial : Env.Initial) : rename_env :=
  (Env.initial_identifiers initial).foldl enter_public empty_env

def programWithInitial (initial : Env.Initial) (p : program) : program :=
  let env := reserve_public (reserve_builtins initial) p
  (globdecls_fuel (Cutil.program_budget p) env p).1

def program (p : program) : program := programWithInitial {} p

end LCC.Cparser.Rename
