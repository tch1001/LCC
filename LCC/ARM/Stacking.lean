/- CompCert backend/Stacking.v with ARM32 pointers and ABI-specific bounds. -/
import LCC.ARM.Bounds

namespace LCC.ARM.Stacking

/-- `Stacking.offset_local`: concrete byte offset of a local stack slot. -/
def offset_local (fe : FrameEnv) (x : Int) : Int :=
  fe.fe_ofs_local + 4 * x

/-- `Stacking.offset_arg`: concrete byte offset of an argument stack slot. -/
def offset_arg (x : Int) : Int :=
  fe_ofs_arg + 4 * x

/-- `Stacking.save_callee_save_rec`. -/
def save_callee_save_rec : List Mreg → Int → Mach.Code → Mach.Code
  | [], _, k => k
  | r :: rl, ofs, k =>
      let ty := mreg_type r
      let sz := typesize ty
      let ofs₁ := align ofs sz
      .Msetstack r (I32.repr ofs₁) ty ::
        save_callee_save_rec rl (ofs₁ + sz) k

/-- `Stacking.save_callee_save`. -/
def save_callee_save (fe : FrameEnv) (k : Mach.Code) : Mach.Code :=
  save_callee_save_rec fe.fe_used_callee_save fe.fe_ofs_callee_save k

/-- `Stacking.restore_callee_save_rec`. -/
def restore_callee_save_rec : List Mreg → Int → Mach.Code → Mach.Code
  | [], _, k => k
  | r :: rl, ofs, k =>
      let ty := mreg_type r
      let sz := typesize ty
      let ofs₁ := align ofs sz
      .Mgetstack (I32.repr ofs₁) ty r ::
        restore_callee_save_rec rl (ofs₁ + sz) k

/-- `Stacking.restore_callee_save`. -/
def restore_callee_save (fe : FrameEnv) (k : Mach.Code) : Mach.Code :=
  restore_callee_save_rec fe.fe_used_callee_save fe.fe_ofs_callee_save k

/-! ## Simplification of loads and stores -/

/-- `Stacking.simplify_store`. -/
def simplify_store : MemoryChunk → MemoryChunk
  | .Mbool | .Mint8signed => .Mint8unsigned
  | .Mint16signed => .Mint16unsigned
  | chunk => chunk

/-- `Stacking.simplify_load`. -/
def simplify_load : MemoryChunk → MemoryChunk
  | .Mbool => .Mint8unsigned
  | chunk => chunk

/-! ## Code transformation -/

/-- `Stacking.transl_op`. -/
def transl_op (fe : FrameEnv) (op : Operation) : Operation :=
  shift_stack_operation fe.fe_stack_data op

/-- `Stacking.transl_addr`. -/
def transl_addr (fe : FrameEnv) (addr : Addressing) : Addressing :=
  shift_stack_addressing fe.fe_stack_data addr

/-- `Stacking.transl_builtin_arg`. -/
def transl_builtin_arg (fe : FrameEnv) :
    BuiltinArg Loc → BuiltinArg Mreg
  | .BA (.R r) => .BA r
  | .BA (.S .Local ofs ty) =>
      .BA_loadstack (chunk_of_type ty) (I32.repr (offset_local fe ofs))
  | .BA (.S _ _ _) => .BA_int I32.zero
  | .BA_int n => .BA_int n
  | .BA_long n => .BA_long n
  | .BA_float n => .BA_float n
  | .BA_single n => .BA_single n
  | .BA_loadstack chunk ofs =>
      .BA_loadstack chunk (I32.add ofs (I32.repr fe.fe_stack_data))
  | .BA_addrstack ofs =>
      .BA_addrstack (I32.add ofs (I32.repr fe.fe_stack_data))
  | .BA_loadglobal chunk id ofs => .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => .BA_addrglobal id ofs
  | .BA_splitlong hi lo =>
      .BA_splitlong (transl_builtin_arg fe hi) (transl_builtin_arg fe lo)
  | .BA_addptr a₁ a₂ =>
      .BA_addptr (transl_builtin_arg fe a₁) (transl_builtin_arg fe a₂)

/-- `Stacking.transl_instr`: prepend the Mach translation of one Linear
    instruction to continuation `k`. -/
def transl_instr (fe : FrameEnv) (instr : Linear.Instruction)
    (k : Mach.Code) : Mach.Code :=
  match instr with
  | .Lgetstack sl ofs ty r =>
      match sl with
      | .Local =>
          .Mgetstack (I32.repr (offset_local fe ofs)) ty r :: k
      | .Incoming =>
          .Mgetparam (I32.repr (offset_arg ofs)) ty r :: k
      | .Outgoing =>
          .Mgetstack (I32.repr (offset_arg ofs)) ty r :: k
  | .Lsetstack r sl ofs ty =>
      match sl with
      | .Local =>
          .Msetstack r (I32.repr (offset_local fe ofs)) ty :: k
      | .Incoming => k
      | .Outgoing =>
          .Msetstack r (I32.repr (offset_arg ofs)) ty :: k
  | .Lop op args res => .Mop (transl_op fe op) args res :: k
  | .Lload chunk addr args dst =>
      .Mload (simplify_load chunk) (transl_addr fe addr) args dst :: k
  | .Lstore chunk addr args src =>
      .Mstore (simplify_store chunk) (transl_addr fe addr) args src :: k
  | .Lcall sig ros => .Mcall sig ros :: k
  | .Ltailcall sig ros =>
      restore_callee_save fe (.Mtailcall sig ros :: k)
  | .Lbuiltin ef args dst =>
      .Mbuiltin ef (args.map (transl_builtin_arg fe)) dst :: k
  | .Llabel lbl => .Mlabel lbl :: k
  | .Lgoto lbl => .Mgoto lbl :: k
  | .Lcond cond args lbl => .Mcond cond args lbl :: k
  | .Ljumptable arg table => .Mjumptable arg table :: k
  | .Lreturn => restore_callee_save fe (.Mreturn :: k)

/-- `Stacking.transl_code`. -/
def transl_code (fe : FrameEnv) (il : List Linear.Instruction) : Mach.Code :=
  il.foldr (transl_instr fe) []

/-- `Stacking.transl_body`. -/
def transl_body (f : Linear.Function) (fe : FrameEnv) : Mach.Code :=
  save_callee_save fe (transl_code fe f.fn_code)

/-- `Stacking.transf_function`. -/
def transf_function (cfg : Config) (f : Linear.Function) : Res Mach.Function :=
  let fe := make_env (Bounds.function_bounds cfg f)
  if !Lineartyping.wt_function cfg f then
    .error (msg "Ill-formed Linear code")
  else if I32.max_unsigned < fe.fe_size then
    .error (msg "Too many spilled variables, stack size exceeded")
  else
    .ok
      { fn_sig := f.fn_sig
        fn_code := transl_body f fe
        fn_stacksize := fe.fe_size
        fn_link_ofs := I32.repr fe.fe_ofs_link
        fn_retaddr_ofs := I32.repr fe.fe_ofs_retaddr }

def transf_fundef (cfg : Config) : Linear.Fundef → Res Mach.Fundef :=
  transf_partial_fundef (transf_function cfg)

def transf_globdef (cfg : Config) :
    Ident × Globdef Linear.Fundef Unit → Res (Ident × Globdef Mach.Fundef Unit)
  | (id,.Gfun f) =>
    match transf_fundef cfg f with
    | .ok tf => .ok (id,.Gfun tf)
    | .error m => .error (.MSG "In function " :: .CTX id :: .MSG ": " :: m)
  | (id,.Gvar v) => .ok (id,.Gvar v)

def transf_program (cfg : Config) (p : Linear.Program) : Res Mach.Program := do
  let gl ← Res.mmap (transf_globdef cfg) p.prog_defs
  return ⟨gl,p.prog_public,p.prog_main⟩

theorem transf_function_inv {cfg : Config} {f : Linear.Function} {tf : Mach.Function}
    (h : transf_function cfg f = .ok tf) :
    let fe := make_env (Bounds.function_bounds cfg f)
    Lineartyping.wt_function cfg f = true ∧ fe.fe_size ≤ I32.max_unsigned ∧
    tf = ⟨f.fn_sig,transl_body f fe,fe.fe_size,I32.repr fe.fe_ofs_link,
      I32.repr fe.fe_ofs_retaddr⟩ := by
  unfold transf_function at h
  dsimp only at h ⊢
  split at h
  · cases h
  next ht =>
    split at h
    · cases h
    · cases h
      exact ⟨by simpa using ht,by omega,rfl⟩

end LCC.ARM.Stacking
