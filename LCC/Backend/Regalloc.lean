/-
  LCC — Lean C Compiler
  Port of backend/Regalloc.ml (OCaml, unverified in CompCert too):
  register allocation by coloring of an interference graph.

  The algorithm in a nutshell:

  - Split live ranges
  - Convert from RTL to XTL
  - Eliminate dead code
  - Repeat:
      . Construct interference graph
      . Color interference graph using IRC algorithm
      . Check for variables that were spilled and must be in registers
      . If none, convert to LTL and exit.
      . If some, insert spill and reload instructions and try again
    End Repeat

  The result is *not* trusted: `Allocation.transf_function` runs the
  verified validator `Allocation.check_function` on it, exactly as
  CompCert's `Allocation.v` does with the OCaml oracle.

  Modelling of OCaml mutability / effects:
  - Fresh temporaries (`XTL.new_temp`, `twin_reg`) come from `XTL.TempM`;
    the whole pipeline runs in `RM := StateT XTL.TempState Res`, the
    `Res` layer playing the role of the OCaml exceptions `Bad_LTL`,
    `Timeout` (and `Errors.Error`).
  - `spill_costs` accumulates its `var_stats` table in a `PTree` threaded
    through a fold; the OCaml closure `get_stats` becomes a lookup with a
    zero default.
  - The interference graph is built in `IRC.IRCM` (a state monad over
    `IRC.graph`); `find_coloring` runs it and returns the pure colouring.
  - `max_age`/`max_num_eqs` (global refs, set per spilling round) are
    parameters of `spill_instr`/`spill_block`.
  - `make_parmove`'s arrays (`src`, `status`) and its reversed `code`
    accumulator live in a small record (`ParmoveState`) threaded through
    the pure functions `Parmove.move_one`/`Parmove.move_loop`.
  - The `Bad_LTL` and `Timeout` exceptions become `Errors.Error` messages
    (`Regalloc.Bad_LTL`, `Regalloc.Timeout`), raised through `RM`.
  - `regalloc_with_trace` provides the source `-dalloctrace` dumps as an
    optional pure string result.  The `assert false`/`printf` paths of
    `tospill_instr` remain silent (a bad allocation surfaces as `Bad_LTL`
    or is rejected by the validator).
  - OCaml evaluates function arguments right to left, which fixes the
    numbering of temporaries; the port allocates temporaries in reading
    order.  Only the numbering differs, never the code shape.
-/
import LCC.Backend.XTL
import LCC.Backend.Splitting
import LCC.Backend.IRC
import LCC.Backend.RTLtyping
import LCC.Backend.LTL
import LCC.Backend.Conventions
import LCC.Backend.Allocation
import LCC.Backend.PrintXTL
import LCC.Backend.PrintLTL

namespace LCC
namespace Regalloc

open XTL
open Typ

/-! ## Detection of 2-address operations -/

/-- `Regalloc.is_two_address`.  The OCaml `assert false` on an empty
    argument list becomes `none`. -/
def is_two_address (op : Operation) (args : List α) : Option (α × List α) :=
  if two_address_op op then
    match args with
    | [] => none
    | arg1 :: argl => some (arg1, argl)
  else none

/-- `Coqlib.sum_left_map`. -/
def sum_left_map (f : A → B) : Sum A C → Sum B C
  | .inl a => .inl (f a)
  | .inr c => .inr c

/-! ## Initial conversion from RTL to XTL -/

/-- `Regalloc.vreg`. -/
def vreg (tyenv : RTLtyping.regenv) (r : reg) : var := .V r (tyenv r)

/-- `Regalloc.vregs`. -/
def vregs (tyenv : RTLtyping.regenv) (rl : List reg) : List var :=
  rl.map (vreg tyenv)

/-- `Regalloc.constrain_reg`. -/
def constrain_reg (v : var) : Option mreg → var
  | none => v
  | some mr => .L (.R mr)

/-- `Regalloc.constrain_regs`. -/
def constrain_regs : List var → List (Option mreg) → List var
  | [], _ => []
  | vl, [] => vl
  | _ :: vl', some mr1 :: cl' => .L (.R mr1) :: constrain_regs vl' cl'
  | v1 :: vl', none :: cl' => v1 :: constrain_regs vl' cl'

/-- `Regalloc.move`: a move through a temporary when a stack register
    (`FP0`) is involved. -/
def move (v1 v2 : var) (k : List Instruction) : TempM (List Instruction) := do
  if v1 = v2 then
    return k
  else if XTL.is_stack_reg v1 then
    let t ← new_temp (typeof v2)
    return .Xmove v1 t :: .Xmove t v2 :: k
  else if XTL.is_stack_reg v2 then
    let t ← new_temp (typeof v1)
    return .Xmove v1 t :: .Xmove t v2 :: k
  else
    return .Xmove v1 v2 :: k

/-- `Regalloc.movelist`.  Lists of different lengths (`assert false`)
    stop at the shorter one. -/
def movelist : List var → List var → List Instruction → TempM (List Instruction)
  | [], [], k => return k
  | v1 :: vl1, v2 :: vl2, k => do move v1 v2 (← movelist vl1 vl2 k)
  | _, _, k => return k

/-- Tail of `Regalloc.parmove_regs2locs`/`parmove_locs2regs`: emit the
    accumulated parallel move. -/
private def finish_parmove (srcs' dsts' : List var) (k : List Instruction) :
    TempM (List Instruction) := do
  match srcs', dsts' with
  | [], [] => return k
  | [src], [dst] => move src dst k
  | _, _ =>
      -- `Xparmove(srcs', dsts', new_temp Tint, new_temp Tfloat)`: OCaml
      -- evaluates constructor arguments right to left, so the float
      -- temporary is allocated *first* and gets the lower number.
      let ftmp ← new_temp Tfloat
      let itmp ← new_temp Tint
      return .Xparmove srcs' dsts' itmp ftmp :: k

/-- `Regalloc.parmove_regs2locs`: move pseudo-registers `srcs` to the
    locations `dsts` (arguments of a call / result of a return). -/
def parmove_regs2locs (tyenv : RTLtyping.regenv) (srcs : List reg)
    (dsts : List (Rpair loc)) (k : List Instruction) : TempM (List Instruction) :=
  let rec expand (srcs' dsts' : List var) :
      List reg → List (Rpair loc) → TempM (List Instruction)
    | [], [] => finish_parmove srcs' dsts' k
    | r :: rl, .One l :: ll =>
        let ty := tyenv r
        expand (.V r ty :: srcs') (.L l :: dsts') rl ll
    | r :: rl, .Twolong l1 l2 :: ll => do
        -- assert (tyenv r = Tlong)
        if Archi.splitlong then
          let tw ← twin_reg r
          expand (.V r Tint :: .V tw Tint :: srcs') (.L l1 :: .L l2 :: dsts') rl ll
        else
          let rest ← expand srcs' dsts' rl ll
          return .Xop .Ohighlong [.V r Tlong] (.L l1) ::
                 .Xop .Olowlong [.V r Tlong] (.L l2) :: rest
    | _, _ => finish_parmove srcs' dsts' k   -- assert false
  expand [] [] srcs dsts

/-- `Regalloc.parmove_locs2regs`: move the locations `srcs` (parameters /
    call results) to pseudo-registers `dsts`. -/
def parmove_locs2regs (tyenv : RTLtyping.regenv) (srcs : List (Rpair loc))
    (dsts : List reg) (k : List Instruction) : TempM (List Instruction) :=
  let rec expand (srcs' dsts' : List var) :
      List (Rpair loc) → List reg → TempM (List Instruction)
    | [], [] => finish_parmove srcs' dsts' k
    | .One l :: ll, r :: rl =>
        let ty := tyenv r
        expand (.L l :: srcs') (.V r ty :: dsts') ll rl
    | .Twolong l1 l2 :: ll, r :: rl => do
        -- assert (tyenv r = Tlong)
        if Archi.splitlong then
          let tw ← twin_reg r
          expand (.L l1 :: .L l2 :: srcs') (.V r Tint :: .V tw Tint :: dsts') ll rl
        else
          let rest ← expand srcs' dsts' ll rl
          return .Xop .Omakelong [.L l1, .L l2] (.V r Tlong) :: rest
    | _, _ => finish_parmove srcs' dsts' k   -- assert false
  expand [] [] srcs dsts

/-- `Regalloc.convert_builtin_arg`. -/
def convert_builtin_arg (tyenv : RTLtyping.regenv) :
    BuiltinArg reg → TempM (BuiltinArg var)
  | .BA r => do
      let ty := tyenv r
      if Archi.splitlong && ty = Tlong then
        let tw ← twin_reg r
        return .BA_splitlong (.BA (.V r Tint)) (.BA (.V tw Tint))
      else
        return .BA (.V r ty)
  | .BA_int n => return .BA_int n
  | .BA_long n => return .BA_long n
  | .BA_float n => return .BA_float n
  | .BA_single n => return .BA_single n
  | .BA_loadstack chunk ofs => return .BA_loadstack chunk ofs
  | .BA_addrstack ofs => return .BA_addrstack ofs
  | .BA_loadglobal chunk id ofs => return .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => return .BA_addrglobal id ofs
  | .BA_splitlong hi lo => do
      -- Right to left, as in OCaml.
      let lo ← convert_builtin_arg tyenv lo
      return .BA_splitlong (← convert_builtin_arg tyenv hi) lo
  | .BA_addptr a1 a2 => do
      let a2 ← convert_builtin_arg tyenv a2
      return .BA_addptr (← convert_builtin_arg tyenv a1) a2

/-- `Regalloc.convert_builtin_res`.  `BR_splitlong` is `assert false` in
    the OCaml (RTL never produces it); it is converted structurally. -/
def convert_builtin_res (tyenv : RTLtyping.regenv) :
    BuiltinRes reg → TempM (BuiltinRes var)
  | .BR r => do
      let ty := tyenv r
      if Archi.splitlong && ty = Tlong then
        let tw ← twin_reg r
        return .BR_splitlong (.BR (.V r Tint)) (.BR (.V tw Tint))
      else
        return .BR (.V r ty)
  | .BR_none => return .BR_none
  | .BR_splitlong hi lo => do
      return .BR_splitlong (← convert_builtin_res tyenv hi) (← convert_builtin_res tyenv lo)

/-- `Regalloc.constrain_builtin_arg`. -/
def constrain_builtin_arg (a : BuiltinArg var) (cl : List (Option mreg)) :
    BuiltinArg var × List (Option mreg) :=
  match a, cl with
  | .BA _, none :: cl' => (a, cl')
  | .BA _, some mr :: cl' => (.BA (.L (.R mr)), cl')
  | .BA_splitlong hi lo, _ =>
      let (hi', cl1) := constrain_builtin_arg hi cl
      let (lo', cl2) := constrain_builtin_arg lo cl1
      (.BA_splitlong hi' lo', cl2)
  | .BA_addptr a1 a2, _ =>
      let (a1', cl1) := constrain_builtin_arg a1 cl
      let (a2', cl2) := constrain_builtin_arg a2 cl1
      (.BA_addptr a1' a2', cl2)
  | _, _ => (a, cl)

/-- `Regalloc.constrain_builtin_args`. -/
def constrain_builtin_args : List (BuiltinArg var) → List (Option mreg) →
    List (BuiltinArg var) × List (Option mreg)
  | [], cl => ([], cl)
  | a :: al, cl =>
      let (a', cl1) := constrain_builtin_arg a cl
      let (al', cl2) := constrain_builtin_args al cl1
      (a' :: al', cl2)

/-- `Regalloc.constrain_builtin_res`. -/
def constrain_builtin_res (a : BuiltinRes var) (cl : List (Option mreg)) :
    BuiltinRes var × List (Option mreg) :=
  match a, cl with
  | .BR _, none :: cl' => (a, cl')
  | .BR _, some mr :: cl' => (.BR (.L (.R mr)), cl')
  | .BR_splitlong hi lo, _ =>
      let (hi', cl1) := constrain_builtin_res hi cl
      let (lo', cl2) := constrain_builtin_res lo cl1
      (.BR_splitlong hi' lo', cl2)
  | _, _ => (a, cl)

/-- `Regalloc.block_of_RTL_instr`: the XTL basic block corresponding to
    the given RTL instruction.  Move and parallel move instructions are
    introduced to honor calling conventions and register constraints on
    some operations.  64-bit integer variables are split in two 32-bit
    halves if `Archi.splitlong` is true. -/
def block_of_RTL_instr (funsig : Signature) (tyenv : RTLtyping.regenv) :
    RTL.Instruction → TempM block
  | .Inop s => return [.Xbranch s]
  | .Iop .Omove [arg] res s => do
      if Archi.splitlong && tyenv arg = Tlong then
        -- OCaml evaluates the arguments of a constructor from right to
        -- left: the twin of `res` is numbered before the twin of `arg`.
        let tres ← twin_reg res
        let targ ← twin_reg arg
        return [.Xmove (.V arg Tint) (.V res Tint),
                .Xmove (.V targ Tint) (.V tres Tint),
                .Xbranch s]
      else
        return [.Xmove (vreg tyenv arg) (vreg tyenv res), .Xbranch s]
  | .Iop .Omakelong [arg1, arg2] res s => do
      if Archi.splitlong then
        let tres ← twin_reg res
        return [.Xmove (.V arg1 Tint) (.V res Tint),
                .Xmove (.V arg2 Tint) (.V tres Tint),
                .Xbranch s]
      else
        block_of_generic_op funsig tyenv .Omakelong [arg1, arg2] res s
  | .Iop .Olowlong [arg] res s => do
      if Archi.splitlong then
        let targ ← twin_reg arg
        return [.Xmove (.V targ Tint) (.V res Tint), .Xbranch s]
      else
        block_of_generic_op funsig tyenv .Olowlong [arg] res s
  | .Iop .Ohighlong [arg] res s => do
      if Archi.splitlong then
        return [.Xmove (.V arg Tint) (.V res Tint), .Xbranch s]
      else
        block_of_generic_op funsig tyenv .Ohighlong [arg] res s
  | .Iop op args res s => block_of_generic_op funsig tyenv op args res s
  | .Iload chunk addr args dst s => do
      if Archi.splitlong && chunk = .Mint64 then
        match offset_addressing addr 4 with
        | none =>   -- assert false
            return [.Xload chunk addr (vregs tyenv args) (vreg tyenv dst), .Xbranch s]
        | some addr' =>
            let tdst ← twin_reg dst
            return [.Xload .Mint32 addr (vregs tyenv args)
                      (.V (if Archi.big_endian then dst else tdst) Tint),
                    .Xload .Mint32 addr' (vregs tyenv args)
                      (.V (if Archi.big_endian then tdst else dst) Tint),
                    .Xbranch s]
      else
        return [.Xload chunk addr (vregs tyenv args) (vreg tyenv dst), .Xbranch s]
  | .Istore chunk addr args src s => do
      if Archi.splitlong && chunk = .Mint64 then
        match offset_addressing addr 4 with
        | none =>   -- assert false
            return [.Xstore chunk addr (vregs tyenv args) (vreg tyenv src), .Xbranch s]
        | some addr' =>
            let tsrc ← twin_reg src
            return [.Xstore .Mint32 addr (vregs tyenv args)
                      (.V (if Archi.big_endian then src else tsrc) Tint),
                    .Xstore .Mint32 addr' (vregs tyenv args)
                      (.V (if Archi.big_endian then tsrc else src) Tint),
                    .Xbranch s]
      else
        return [.Xstore chunk addr (vregs tyenv args) (vreg tyenv src), .Xbranch s]
  | .Icall sg ros args res s => do
      let args' := loc_arguments sg
      let res' : List (Rpair loc) := [map_rpair (fun r => .R r) (loc_result sg)]
      let k ← parmove_locs2regs tyenv res' [res] [.Xbranch s]
      parmove_regs2locs tyenv args args'
        (.Xcall sg (sum_left_map (vreg tyenv) ros) (vlocpairs args') (vlocpairs res') :: k)
  | .Itailcall sg ros args => do
      let args' := loc_arguments sg
      parmove_regs2locs tyenv args args'
        [.Xtailcall sg (sum_left_map (vreg tyenv) ros) (vlocpairs args')]
  | .Ibuiltin ef args res s => do
      let (cargs, cres) := mregs_for_builtin ef
      let args1 ← args.mapM (convert_builtin_arg tyenv)
      let res1 ← convert_builtin_res tyenv res
      let (args2, _) := constrain_builtin_args args1 cargs
      let (res2, _) := constrain_builtin_res res1 cres
      let k ← movelist (params_of_builtin_res res2) (params_of_builtin_res res1) [.Xbranch s]
      movelist (params_of_builtin_args args1) (params_of_builtin_args args2)
        (.Xbuiltin ef args2 res2 :: k)
  | .Icond cond args s1 s2 => return [.Xcond cond (vregs tyenv args) s1 s2]
  | .Ijumptable arg tbl => return [.Xjumptable (vreg tyenv arg) tbl]
  | .Ireturn none => return [.Xreturn []]
  | .Ireturn (some arg) => do
      let args' : List (Rpair loc) := [map_rpair (fun r => .R r) (loc_result funsig)]
      parmove_regs2locs tyenv [arg] args' [.Xreturn (vlocpairs args')]
where
  /-- The general `RTL.Iop(op, args, res, s)` case: register constraints
      (`mregs_for_operation`) and two-address operations. -/
  block_of_generic_op (_funsig : Signature) (tyenv : RTLtyping.regenv)
      (op : Operation) (args : List reg) (res : reg) (s : node) : TempM block := do
    let (cargs, cres) := mregs_for_operation op
    let args1 := vregs tyenv args
    let res1 := vreg tyenv res
    let args2 := constrain_regs args1 cargs
    let res2 := constrain_reg res1 cres
    let (args3, res3) ←
      match is_two_address op args2 with
      | none => pure (args2, res2)
      | some (arg, args2') =>
          if arg = res2 || !(args2'.contains res2) then
            pure (args2, res2)
          else do
            let t ← new_temp (tyenv res)
            pure (t :: args2', t)
    let k ← move res3 res1 [.Xbranch s]
    movelist args1 args3 (.Xop op args3 res3 :: k)

/-- `Regalloc.next_pc`: one above the `pc` nodes of the given RTL function. -/
def next_pc (f : RTL.Function) : node :=
  PTree.fold (fun npc pc _ => if Pos.lt pc npc then npc else pc.succ) f.fn_code .xH

/-- Monadic `PTree.map1`.

    `PTree.map1'` builds `Node111 (map1' f l) (f x) (map1' f r)` and OCaml
    evaluates constructor arguments **right to left**, so the effects run
    right subtree, node, left subtree — the reverse of `PTree.elements`. -/
def mapCodeM [Monad m] (g : A → m B) (c : PTree.t A) : m (PTree.t B) :=
  (PTree.elements c).reverse.foldlM
    (fun acc (pi : Pos × A) => do return PTree.set pi.1 (← g pi.2) acc)
    (PTree.empty _)

/-- `Regalloc.function_of_RTL_function`: translate an RTL function to an
    XTL function.  A fresh entry block moves the parameters. -/
def function_of_RTL_function (f : RTL.Function) (tyenv : RTLtyping.regenv) :
    TempM xfunction := do
  let xc ← mapCodeM (block_of_RTL_instr f.fn_sig tyenv) f.fn_code
  -- Add moves for function parameters
  let pc_entrypoint := next_pc f
  let b_entrypoint ← parmove_locs2regs tyenv (loc_parameters f.fn_sig) f.fn_params
    [.Xbranch f.fn_entrypoint]
  return { fn_sig := f.fn_sig,
           fn_stacksize := f.fn_stacksize,
           fn_entrypoint := pc_entrypoint,
           fn_code := PTree.set pc_entrypoint b_entrypoint xc }

/-! ## Liveness analysis -/

/-- `Regalloc.vset_removelist` (`List.fold_right VSet.remove`). -/
def vset_removelist (vl : List var) (after : VSet) : VSet :=
  vl.foldr VSet.remove after

/-- `Regalloc.vset_addlist` (`List.fold_right VSet.add`). -/
def vset_addlist (vl : List var) (after : VSet) : VSet :=
  vl.foldr VSet.add after

/-- `Regalloc.vset_addros`. -/
def vset_addros (vos : Sum var Ident) (after : VSet) : VSet :=
  match vos with
  | .inl v => VSet.add v after
  | .inr _ => after

/-- `Regalloc.vset_addarg`. -/
def vset_addarg : BuiltinArg var → VSet → VSet
  | .BA v, after => VSet.add v after
  | .BA_splitlong hi lo, after => vset_addarg hi (vset_addarg lo after)
  | .BA_addptr a1 a2, after => vset_addarg a1 (vset_addarg a2 after)
  | _, after => after

/-- `Regalloc.vset_addargs`. -/
def vset_addargs (al : List (BuiltinArg var)) (after : VSet) : VSet :=
  al.foldr vset_addarg after

/-- `Regalloc.vset_removeres`. -/
def vset_removeres : BuiltinRes var → VSet → VSet
  | .BR v, after => VSet.remove v after
  | .BR_none, after => after
  | .BR_splitlong hi lo, after => vset_removeres hi (vset_removeres lo after)

/-- `Regalloc.live_before`. -/
def live_before (instr : Instruction) (after : VSet) : VSet :=
  match instr with
  | .Xmove src dst | .Xspill src dst | .Xreload src dst =>
      if VSet.mem dst after || XTL.is_stack_reg src
      then VSet.add src (VSet.remove dst after)
      else after
  | .Xparmove srcs dsts _ _ =>
      vset_addlist srcs (vset_removelist dsts after)
  | .Xop _ args res =>
      if VSet.mem res after
      then vset_addlist args (VSet.remove res after)
      else after
  | .Xload _ _ args dst =>
      if VSet.mem dst after
      then vset_addlist args (VSet.remove dst after)
      else after
  | .Xstore _ _ args src =>
      vset_addlist args (VSet.add src after)
  | .Xcall _ ros args res =>
      vset_addlist args (vset_addros ros (vset_removelist res after))
  | .Xtailcall _ ros args =>
      vset_addlist args (vset_addros ros VSet.empty)
  | .Xbuiltin (.EF_debug _ _ _) _ res =>
      vset_removeres res after
  | .Xbuiltin _ args res =>
      vset_addargs args (vset_removeres res after)
  | .Xbranch _ => after
  | .Xcond _ args _ _ => args.foldr VSet.add after
  | .Xjumptable arg _ => VSet.add arg after
  | .Xreturn args => vset_addlist args VSet.empty

/-- `Regalloc.live_before_block`. -/
def live_before_block : block → VSet → VSet
  | [], after => after
  | instr :: blk, after => live_before instr (live_before_block blk after)

/-- `Regalloc.transfer_live`. -/
def transfer_live (f : xfunction) (pc : node) (after : VSet) : VSet :=
  match PTree.get pc f.fn_code with
  | none => VSet.empty
  | some blk => live_before_block blk after

/-- `Regalloc.liveness_analysis`
    (`Backward_Dataflow_Solver(VSetLat)(NodeSetBackward)`, the lattice
    instance living in `XTL.lean`).  `None -> assert false` becomes an
    error. -/
def liveness_analysis (f : xfunction) : Res (PMap.t VSet) :=
  match BackwardDataflowSolver.fixpoint (sigma := NodeSetBackward)
      f.fn_code successors_block (transfer_live f) with
  | none => .error (msg "liveness analysis diverges")
  | some lv => .ok lv

/-- `Regalloc.pair_block_live`: pair the instructions of a block with
    their live-before sets. -/
def pair_block_live (blk : block) (after : VSet) : List (Instruction × VSet) :=
  let rec pair_rec (accu : List (Instruction × VSet)) (after : VSet) :
      List Instruction → List (Instruction × VSet)
    | [] => accu
    | instr :: blk =>
        let before := live_before instr after
        pair_rec ((instr, before) :: accu) before blk
  pair_rec [] after blk.reverse

/-! ## Dead code elimination

  Eliminate pure instructions whose results are not used later.
  Also: remove dead registers from debug annotations. -/

/-- `Regalloc.dce_parmove`. -/
def dce_parmove : List var → List var → VSet → List var × List var
  | [], [], _ => ([], [])
  | src1 :: srcs, dst1 :: dsts, after =>
      let (srcs', dsts') := dce_parmove srcs dsts after
      if VSet.mem dst1 after || XTL.is_stack_reg src1
      then (src1 :: srcs', dst1 :: dsts')
      else (srcs', dsts')
  | _, _, _ => ([], [])   -- assert false

/-- `Regalloc.keep_builtin_arg`. -/
def keep_builtin_arg (after : VSet) : BuiltinArg var → Bool
  | .BA v => VSet.mem v after
  | .BA_splitlong a1 a2 | .BA_addptr a1 a2 =>
      keep_builtin_arg after a1 && keep_builtin_arg after a2
  | _ => true

/-- `Regalloc.dce_instr`. -/
def dce_instr (instr : Instruction) (after : VSet) (k : List Instruction) :
    List Instruction :=
  match instr with
  | .Xmove src dst =>
      if VSet.mem dst after || XTL.is_stack_reg src then instr :: k else k
  | .Xparmove srcs dsts itmp ftmp =>
      match dce_parmove srcs dsts after with
      | ([], []) => k
      | ([src], [dst]) => .Xmove src dst :: k
      | (srcs', dsts') => .Xparmove srcs' dsts' itmp ftmp :: k
  | .Xop _ _ res =>
      if VSet.mem res after then instr :: k else k
  | .Xload _ _ _ dst =>
      if VSet.mem dst after then instr :: k else k
  | .Xbuiltin (.EF_debug kind txt targs) args res =>
      let across := vset_removeres res after
      .Xbuiltin (.EF_debug kind txt targs) (args.filter (keep_builtin_arg across)) res :: k
  | _ => instr :: k

/-- `Regalloc.dce_block`. -/
def dce_block : block → VSet → VSet × List Instruction
  | [], after => (after, [])
  | instr :: blk', after =>
      let (after', tblk') := dce_block blk' after
      (live_before instr after', dce_instr instr after' tblk')

/-- `Regalloc.dead_code_elimination`. -/
def dead_code_elimination (f : xfunction) (liveness : PMap.t VSet) : xfunction :=
  { f with fn_code :=
      PTree.map (fun pc blk => (dce_block blk (PMap.get pc liveness)).2) f.fn_code }

/-! ## Spill costs

  Estimate spill costs and count other statistics for every variable.
  Variables that must not be spilled are given infinite costs. -/

/-- The `costs` table of `Regalloc.spill_costs`. -/
abbrev Costs := PTree.t IRC.var_stats

namespace SpillCosts

/-- `get_stats` (read side): a fresh `{cost = 0; usedefs = 0}` on a miss. -/
def get_stats (costs : Costs) (r : reg) : IRC.var_stats :=
  (PTree.get r costs).getD { cost := 0, usedefs := 0 }

/-- `charge amount uses v`.  The saturating addition emulates OCaml's
    63-bit overflow check (`if c1 >= 0 then c1 else max_int`). -/
def charge (amount uses : Int) (v : var) (costs : Costs) : Costs :=
  match v with
  | .L _ => costs
  | .V r _ =>
      let st := get_stats costs r
      let st :=
        if st.cost < 0 then
          -- the variable must be spilled, don't change its cost
          st   -- assert (amount < max_int)
        else
          let c1 := st.cost + amount
          let c2 := if c1 > IRC.max_int then IRC.max_int else c1
          { st with cost := c2 }
      PTree.set r { st with usedefs := st.usedefs + uses } costs

/-- `charge_list`. -/
def charge_list (amount uses : Int) (vl : List var) (costs : Costs) : Costs :=
  vl.foldl (fun c v => charge amount uses v c) costs

/-- `charge_ros`. -/
def charge_ros (amount : Int) (ros : Sum var Ident) (costs : Costs) : Costs :=
  match ros with
  | .inl v => charge amount 1 v costs
  | .inr _ => costs

/-- `force_stack_allocation`. -/
def force_stack_allocation (v : var) (costs : Costs) : Costs :=
  match v with
  | .L _ => costs
  | .V r _ =>
      let st := get_stats costs r
      -- assert (st.cost < max_int)
      PTree.set r { st with cost := -1 } costs

/-- `charge_instr`. -/
def charge_instr (costs : Costs) : Instruction → Costs
  | .Xmove src dst =>
      if XTL.is_stack_reg src then
        force_stack_allocation dst costs
      else if XTL.is_stack_reg dst then
        force_stack_allocation src costs
      else
        charge 1 1 dst (charge 1 1 src costs)
  | .Xreload src dst =>
      -- dest must not be spilled!
      charge IRC.max_int 1 dst (charge 1 1 src costs)
  | .Xspill src dst =>
      -- source must not be spilled!
      charge 1 1 dst (charge IRC.max_int 1 src costs)
  | .Xparmove srcs dsts itmp ftmp =>
      -- temps must not be spilled
      charge IRC.max_int 0 ftmp (charge IRC.max_int 0 itmp
        (charge_list 1 1 dsts (charge_list 1 1 srcs costs)))
  | .Xop _ args res => charge 10 1 res (charge_list 10 1 args costs)
  | .Xload _ _ args dst => charge 10 1 dst (charge_list 10 1 args costs)
  | .Xstore _ _ args src => charge 10 1 src (charge_list 10 1 args costs)
  | .Xcall _ vos _ _ => charge_ros 10 vos costs
  | .Xtailcall _ vos _ => charge_ros 10 vos costs
  | .Xbuiltin ef args res =>
      match ef with
      | .EF_annot _ _ _ | .EF_debug _ _ _ => costs
      | .EF_vstore _ | .EF_memcpy _ _ =>
          -- result is not used but should not be spilled
          charge_list IRC.max_int 0 (params_of_builtin_res res)
            (charge_list 10 1 (params_of_builtin_args args) costs)
      | .EF_annot_val _ _ _ =>
          -- like a move
          charge_list 1 1 (params_of_builtin_res res)
            (charge_list 1 1 (params_of_builtin_args args) costs)
      | _ =>
          charge_list 10 1 (params_of_builtin_res res)
            (charge_list 10 1 (params_of_builtin_args args) costs)
  | .Xbranch _ => costs
  | .Xcond _ args _ _ => charge_list 10 1 args costs
  | .Xjumptable arg _ => charge 10 1 arg costs
  | .Xreturn _ => costs

/-- `charge_block`. -/
def charge_block (costs : Costs) (blk : block) : Costs :=
  blk.foldl charge_instr costs

end SpillCosts

/-- The complete spill-cost table computed by `Regalloc.spill_costs`. -/
def spill_cost_table (f : xfunction) : Costs :=
  PTree.fold1 SpillCosts.charge_block f.fn_code (PTree.empty _)

/-- `Regalloc.spill_costs`: the cost function pseudoreg → stats. -/
def spill_costs (f : xfunction) : reg → IRC.var_stats :=
  SpillCosts.get_stats (spill_cost_table f)

/-! ## Construction and coloring of the interference graph -/

section Interferences
open IRC (IRCM)

/-- `Regalloc.add_interfs_def`. -/
def add_interfs_def (res : var) (live : VSet) : IRCM Unit :=
  for v in VSet.elements live do
    if v ≠ res then IRC.add_interf v res

/-- `Regalloc.add_interfs_move`. -/
def add_interfs_move (src dst : var) (live : VSet) : IRCM Unit :=
  for v in VSet.elements live do
    if v ≠ src && v ≠ dst then IRC.add_interf v dst

/-- `Regalloc.add_interfs_destroyed`. -/
def add_interfs_destroyed (live : VSet) (mregs : List mreg) : IRCM Unit :=
  for mr in mregs do
    for v in VSet.elements live do
      IRC.add_interf (.L (.R mr)) v

/-- `Regalloc.add_interfs_caller_save`. -/
def add_interfs_caller_save (live : VSet) : IRCM Unit :=
  for v in VSet.elements live do
    let tv := typeof v
    for mr in all_mregs do
      if !(is_callee_save mr && subtype tv (callee_save_type mr)) then
        IRC.add_interf (.L (.R mr)) v

/-- `Regalloc.add_interfs_live`. -/
def add_interfs_live (live : VSet) (v : var) : IRCM Unit :=
  for v' in VSet.elements live do
    IRC.add_interf v v'

/-- `Regalloc.add_interfs_list`. -/
def add_interfs_list (v : var) (vl : List var) : IRCM Unit :=
  for v' in vl do
    IRC.add_interf v v'

/-- `Regalloc.add_interfs_list_mreg`. -/
def add_interfs_list_mreg (vl : List var) (mr : mreg) : IRCM Unit :=
  for v in vl do
    IRC.add_interf v (.L (.R mr))

/-- `Regalloc.add_interfs_pairwise`. -/
def add_interfs_pairwise : List var → IRCM Unit
  | [] => pure ()
  | v1 :: vl => do add_interfs_list v1 vl; add_interfs_pairwise vl

/-- Is the variable an `Incoming` stack slot? -/
private def is_incoming : var → Bool
  | .L (.S .Incoming _ _) => true
  | _ => false

/-- `Regalloc.add_interfs_instr`. -/
def add_interfs_instr (instr : Instruction) (live : VSet) : IRCM Unit := do
  match instr with
  | .Xmove src dst | .Xspill src dst | .Xreload src dst =>
      IRC.add_pref src dst
      add_interfs_move src dst live
      -- Reloads from incoming slots can occur when some 64-bit
      -- parameters are split and passed as two 32-bit stack locations.
      if is_incoming src then
        add_interfs_def (vmreg temp_for_parent_frame) live
  | .Xparmove srcs dsts itmp ftmp =>
      for (s, d) in srcs.zip dsts do
        IRC.add_pref s d
      -- Interferences with live across
      let across := vset_removelist dsts live
      for d in dsts do add_interfs_live across d
      add_interfs_live across itmp; add_interfs_live across ftmp
      -- All destinations must be pairwise different
      add_interfs_pairwise dsts
      -- The temporaries must be different from sources and dests
      add_interfs_list itmp srcs; add_interfs_list itmp dsts
      add_interfs_list ftmp srcs; add_interfs_list ftmp dsts
      -- Take into account destroyed reg when accessing Incoming param
      if srcs.any is_incoming then
        add_interfs_list (vmreg temp_for_parent_frame) dsts
        add_interfs_live across (vmreg temp_for_parent_frame)
  | .Xop op args res =>
      match is_two_address op args with
      | none =>
          add_interfs_def res live
      | some (arg1, argl) =>
          -- Treat as "res := arg1; res := op(res, argl)"
          add_interfs_def res live
          IRC.add_pref arg1 res
          add_interfs_move arg1 res (vset_addlist (res :: argl) (VSet.remove res live))
      add_interfs_destroyed (VSet.remove res live) (destroyed_by_op op)
  | .Xload chunk addr _ dst =>
      add_interfs_def dst live
      add_interfs_destroyed (VSet.remove dst live) (destroyed_by_load chunk addr)
  | .Xstore chunk addr _ _ =>
      add_interfs_destroyed live (destroyed_by_store chunk addr)
  | .Xcall _ vos _ res =>
      match vos with
      | .inl v =>
          for r in destroyed_at_indirect_call do IRC.add_interf (vmreg r) v
      | .inr _ => pure ()
      add_interfs_caller_save (vset_removelist res live)
  | .Xtailcall _ (.inl v) _ =>
      for r in int_callee_save_regs ++ destroyed_at_indirect_call do
        IRC.add_interf (vmreg r) v
  | .Xtailcall _ (.inr _) _ => pure ()
  | .Xbuiltin ef args res =>
      -- Interferences with live across
      let across := vset_removeres res live
      let vres := params_of_builtin_res res
      for v in vres do add_interfs_live across v
      -- All results must be pairwise different
      add_interfs_pairwise vres
      add_interfs_destroyed across (destroyed_by_builtin ef)
      match ef, args, res with
      | .EF_annot_val _ _ _, [.BA arg], .BR res =>
          -- like a move
          IRC.add_pref arg res
      | .EF_inline_asm _ _ clob, _, _ =>
          let vargs := params_of_builtin_args args
          -- clobbered regs interfere with res and args for GCC compatibility
          for c in clob do
            match register_by_name c with
            | none => pure ()
            | some mr =>
                add_interfs_list_mreg vargs mr
                add_interfs_list_mreg vres mr
      | _, _, _ => pure ()
  | .Xbranch _ => pure ()
  | .Xcond cond _ _ _ =>
      add_interfs_destroyed live (destroyed_by_cond cond)
  | .Xjumptable _ _ =>
      add_interfs_destroyed live destroyed_by_jumptable
  | .Xreturn _ => pure ()

/-- `Regalloc.add_interfs_block`. -/
def add_interfs_block : block → VSet → IRCM VSet
  | [], live => return live
  | instr :: blk', live => do
      let live' ← add_interfs_block blk' live
      add_interfs_instr instr live'
      return live_before instr live'

/-- Materialize the colored graph before creating its lookup closure. Returning
    graph data prevents native uncurrying from repeating allocation per lookup. -/
@[noinline] def coloring_graph_with_costs (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) (costs : Costs) : IRC.graph :=
  let build : IRCM (var → loc) := do
    for (pc, blk) in PTree.elements f.fn_code do
      let _ ← add_interfs_block blk (PMap.get pc liveness)
    add_interfs_destroyed
      (transfer_live f f.fn_entrypoint (PMap.get f.fn_entrypoint liveness))
      destroyed_at_function_entry
    IRC.coloring
  (Id.run (build.run (IRC.initWithConfig config (SpillCosts.get_stats costs)))).2

/-- Materialized coloring with the configured allocator's spill-cost analysis. -/
def coloring_graph (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) : IRC.graph :=
  coloring_graph_with_costs config f liveness (spill_cost_table f)

/-- Lookup interface over a materialized coloring. Allocation rounds bind the
    graph separately so every lookup shares the same computed graph. -/
def find_coloring_with_costs (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) (costs : Costs) : var → loc :=
  IRC.location_of_var (coloring_graph_with_costs config f liveness costs)

/-- Configured form of `Regalloc.find_coloring`, carrying the explicit IRC
    boundary for pragma-reserved machine registers. -/
def find_coloring_with_config (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) : var → loc :=
  find_coloring_with_costs config f liveness (spill_cost_table f)

/-- `Regalloc.find_coloring`: build and colour the graph with the legacy empty
    reserved-register configuration. -/
def find_coloring (f : xfunction) (liveness : PMap.t VSet) : var → loc :=
  find_coloring_with_config IRC.defaultConfig f liveness

end Interferences

/-! ## Determination of variables that need spill code insertion -/

/-- `Regalloc.is_reg`. -/
def is_reg (alloc : var → loc) (v : var) : Bool :=
  match alloc v with
  | .R _ => true
  | .S _ _ _ => false

/-- `Regalloc.add_tospill`. -/
def add_tospill (alloc : var → loc) (v : var) (ts : VSet) : VSet :=
  match alloc v with
  | .R _ => ts
  | .S _ _ _ => VSet.add v ts

/-- `Regalloc.addlist_tospill` (`List.fold_right`). -/
def addlist_tospill (alloc : var → loc) (vl : List var) (ts : VSet) : VSet :=
  vl.foldr (add_tospill alloc) ts

/-- `Regalloc.addros_tospill`. -/
def addros_tospill (alloc : var → loc) (ros : Sum var Ident) (ts : VSet) : VSet :=
  match ros with
  | .inl v => add_tospill alloc v ts
  | .inr _ => ts

/-- `Regalloc.tospill_instr`.  The `Xreload`/`Xspill` cases print an error
    message and `assert false` in the OCaml when the destination (resp. the
    source) was spilled; as announced in the header, such paths are silent
    here — a bad allocation shows up later as `Bad_LTL` or is rejected by the
    validator. -/
def tospill_instr (alloc : var → loc) (instr : Instruction) (ts : VSet) : VSet :=
  match instr with
  | .Xmove src dst =>
      if is_reg alloc src || is_reg alloc dst || alloc src == alloc dst
      then ts
      else VSet.add src (VSet.add dst ts)
  | .Xreload _ _ => ts            -- assert (is_reg alloc dst)
  | .Xspill _ _ => ts             -- assert (is_reg alloc src)
  | .Xparmove _ _ _ _ => ts       -- assert (is_reg alloc itmp && is_reg alloc ftmp)
  | .Xop _ args res =>
      addlist_tospill alloc args (add_tospill alloc res ts)
  | .Xload _ _ args dst =>
      addlist_tospill alloc args (add_tospill alloc dst ts)
  | .Xstore _ _ args src =>
      addlist_tospill alloc args (add_tospill alloc src ts)
  | .Xcall _ vos _ _ => addros_tospill alloc vos ts
  | .Xtailcall _ vos _ => addros_tospill alloc vos ts
  | .Xbuiltin (.EF_annot _ _ _) _ _ => ts
  | .Xbuiltin (.EF_debug _ _ _) _ _ => ts
  | .Xbuiltin _ args res =>
      addlist_tospill alloc (params_of_builtin_args args)
        (addlist_tospill alloc (params_of_builtin_res res) ts)
  | .Xbranch _ => ts
  | .Xcond _ args _ _ => addlist_tospill alloc args ts
  | .Xjumptable arg _ => add_tospill alloc arg ts
  | .Xreturn _ => ts

/-- `Regalloc.tospill_block`. -/
def tospill_block (alloc : var → loc) : block → VSet → VSet
  | [], ts => ts
  | instr :: blk', ts => tospill_block alloc blk' (tospill_instr alloc instr ts)

/-- `Regalloc.tospill_function`. -/
def tospill_function (f : xfunction) (alloc : var → loc) : VSet :=
  PTree.fold1 (fun ts blk => tospill_block alloc blk ts) f.fn_code VSet.empty

/-! ## Spilling

  We follow a semi-naive spilling strategy.  By default, we spill at every
  definition of a variable that could not be allocated a register, and we
  reload before every use.  However, we also maintain a list of equations of
  the form `spilled-var = temp` that keep track of variables that were
  recently spilled or reloaded.  Based on these equations, we can avoid
  reloading a spilled variable if its value is still available in a
  temporary register. -/

/-- The equations `(spilled variable, temporary, date)` threaded through
    `spill_block`. -/
abbrev Eqs := List (var × var × Nat)

/-- `Regalloc.find_reg_containing`. -/
def find_reg_containing (v : var) : Eqs → Option var
  | [] => none
  | (v', t, _) :: eqs => if v' = v then some t else find_reg_containing v eqs

/-- `Regalloc.add`. -/
def add (v t : var) (eqs : Eqs) : Eqs := (v, t, 0) :: eqs

/-- `Regalloc.kill`. -/
def kill (x : var) (eqs : Eqs) : Eqs :=
  eqs.filter (fun (v, t, _) => !(v == x) && !(t == x))

/-- `Regalloc.reload_var`. -/
def reload_var (tospill : VSet) (eqs : Eqs) (v : var) :
    TempM (var × List Instruction × Eqs) := do
  if !VSet.mem v tospill then
    return (v, [], eqs)
  else
    match find_reg_containing v eqs with
    | some t =>
        -- reusing the temporary `t` for `v`
        return (t, [], eqs)
    | none =>
        let t ← new_temp (typeof v)
        return (t, [.Xreload v t], add v t eqs)

/-- `Regalloc.reload_vars`. -/
def reload_vars (tospill : VSet) (eqs : Eqs) :
    List var → TempM (List var × List Instruction × Eqs)
  | [] => return ([], [], eqs)
  | v1 :: vs => do
      let (t1, c1, eqs1) ← reload_var tospill eqs v1
      let (ts, cs, eqs2) ← reload_vars tospill eqs1 vs
      return (t1 :: ts, c1 ++ cs, eqs2)

/-- `Regalloc.reload_arg`. -/
def reload_arg (tospill : VSet) (eqs : Eqs) :
    BuiltinArg var → TempM (BuiltinArg var × List Instruction × Eqs)
  | .BA v => do
      let (t, c1, eqs1) ← reload_var tospill eqs v
      return (.BA t, c1, eqs1)
  | .BA_splitlong hi lo => do
      let (hi', c1, eqs1) ← reload_arg tospill eqs hi
      let (lo', c2, eqs2) ← reload_arg tospill eqs1 lo
      return (.BA_splitlong hi' lo', c1 ++ c2, eqs2)
  | .BA_addptr a1 a2 => do
      let (a1', c1, eqs1) ← reload_arg tospill eqs a1
      let (a2', c2, eqs2) ← reload_arg tospill eqs1 a2
      return (.BA_addptr a1' a2', c1 ++ c2, eqs2)
  | a => return (a, [], eqs)

/-- `Regalloc.reload_args`. -/
def reload_args (tospill : VSet) (eqs : Eqs) :
    List (BuiltinArg var) → TempM (List (BuiltinArg var) × List Instruction × Eqs)
  | [] => return ([], [], eqs)
  | a1 :: al => do
      let (t1, c1, eqs1) ← reload_arg tospill eqs a1
      let (tl, cl, eqs2) ← reload_args tospill eqs1 al
      return (t1 :: tl, c1 ++ cl, eqs2)

/-- `Regalloc.save_var`. -/
def save_var (tospill : VSet) (eqs : Eqs) (v : var) :
    TempM (var × List Instruction × Eqs) := do
  if !VSet.mem v tospill then
    return (v, [], kill v eqs)
  else
    let t ← new_temp (typeof v)
    return (t, [.Xspill t v], add v t (kill v eqs))

/-- `Regalloc.save_res`. -/
def save_res (tospill : VSet) (eqs : Eqs) :
    BuiltinRes var → TempM (BuiltinRes var × List Instruction × Eqs)
  | .BR v => do
      let (t, c1, eqs1) ← save_var tospill eqs v
      return (.BR t, c1, eqs1)
  | .BR_none => return (.BR_none, [], eqs)
  | .BR_splitlong hi lo => do
      let (hi', c1, eqs1) ← save_res tospill eqs hi
      let (lo', c2, eqs2) ← save_res tospill eqs1 lo
      return (.BR_splitlong hi' lo', c1 ++ c2, eqs2)

/-- `Regalloc.trim`: trimming equations when we have too many or when they
    are too old.  The goal is to limit the live range of unspillable
    temporaries.  By setting `max_age` to zero, we can effectively
    deactivate the reuse strategy and fall back to a naive "reload at every
    use" strategy.  The OCaml globals `max_age`/`max_num_eqs` are parameters
    here (`max_num_eqs` is the initial `count`). -/
def trim (max_age : Nat) : Nat → Eqs → Eqs
  | 0, _ => []
  | _, [] => []
  | count + 1, (v, t, date) :: eqs' =>
      if date ≤ max_age
      then (v, t, date + 1) :: trim max_age count eqs'
      else []

/-- `Regalloc.spill_instr`: insertion of spill and reload instructions.
    The `Xreload`/`Xspill` cases are `assert false` in the OCaml (the input
    of a spilling round never contains them); they are the identity here. -/
def spill_instr (max_age max_num_eqs : Nat) (tospill : VSet) (eqs0 : Eqs)
    (instr : Instruction) : TempM (List Instruction × Eqs) := do
  let eqs := trim max_age max_num_eqs eqs0
  match instr with
  | .Xmove src dst =>
      if VSet.mem src tospill && VSet.mem dst tospill then
        let (src', c1, eqs1) ← reload_var tospill eqs src
        return (c1 ++ [.Xspill src' dst], add dst src' (kill dst eqs1))
      else
        return ([instr], kill dst eqs)
  | .Xreload _ _ => return ([instr], eqs)   -- assert false
  | .Xspill _ _ => return ([instr], eqs)    -- assert false
  | .Xparmove _ dsts _ _ =>
      return ([instr], dsts.foldr kill eqs)
  | .Xop op args res =>
      match is_two_address op args with
      | none => do
          let (args', c1, eqs1) ← reload_vars tospill eqs args
          let (res', c2, eqs2) ← save_var tospill eqs1 res
          return (c1 ++ .Xop op args' res' :: c2, eqs2)
      | some (arg1, argl) =>
          match VSet.mem res tospill, VSet.mem arg1 tospill with
          | false, false => do
              let (argl', c1, eqs1) ← reload_vars tospill eqs argl
              return (c1 ++ [.Xop op (arg1 :: argl') res], kill res eqs1)
          | true, false => do
              let tmp ← new_temp (typeof res)
              let (argl', c1, eqs1) ← reload_vars tospill eqs argl
              return (c1 ++ [.Xmove arg1 tmp, .Xop op (tmp :: argl') tmp,
                             .Xspill tmp res],
                      add res tmp (kill res eqs1))
          | false, true => do
              let eqs1 := add arg1 res (kill res eqs)
              let (argl', c1, eqs2) ← reload_vars tospill eqs1 argl
              -- PR#113, PR#122: `Xreload` here causes `res` to become
              -- unspillable in the future.  This is too strong, hence the
              -- `Xmove`.  Alternatively, this `false, true` case could be
              -- removed and the `true, true` case below used instead.
              return (.Xmove arg1 res :: (c1 ++ [.Xop op (res :: argl') res]),
                      kill res eqs2)
          | true, true => do
              let tmp ← new_temp (typeof res)
              let eqs1 := add arg1 tmp eqs
              let (argl', c1, eqs2) ← reload_vars tospill eqs1 argl
              return (.Xreload arg1 tmp ::
                        (c1 ++ [.Xop op (tmp :: argl') tmp, .Xspill tmp res]),
                      add res tmp (kill tmp (kill res eqs2)))
  | .Xload chunk addr args dst => do
      let (args', c1, eqs1) ← reload_vars tospill eqs args
      let (dst', c2, eqs2) ← save_var tospill eqs1 dst
      return (c1 ++ .Xload chunk addr args' dst' :: c2, eqs2)
  | .Xstore chunk addr args src => do
      let (args', c1, eqs1) ← reload_vars tospill eqs args
      let (src', c2, eqs2) ← reload_var tospill eqs1 src
      return (c1 ++ c2 ++ [.Xstore chunk addr args' src'], eqs2)
  | .Xcall sg (.inl v) args res => do
      let (v', c1, _) ← reload_var tospill eqs v
      return (c1 ++ [.Xcall sg (.inl v') args res], [])
  | .Xcall _ (.inr _) _ _ => return ([instr], [])
  | .Xtailcall sg (.inl v) args => do
      let (v', c1, _) ← reload_var tospill eqs v
      return (c1 ++ [.Xtailcall sg (.inl v') args], [])
  | .Xtailcall _ (.inr _) _ => return ([instr], [])
  | .Xbuiltin (.EF_annot _ _ _) _ _ => return ([instr], eqs)
  | .Xbuiltin (.EF_debug _ _ _) _ _ => return ([instr], eqs)
  | .Xbuiltin ef args res => do
      let (args', c1, eqs1) ← reload_args tospill eqs args
      let (res', c2, eqs2) ← save_res tospill eqs1 res
      return (c1 ++ .Xbuiltin ef args' res' :: c2, eqs2)
  | .Xbranch _ => return ([instr], eqs)
  | .Xcond cond args s1 s2 => do
      let (args', c1, eqs1) ← reload_vars tospill eqs args
      return (c1 ++ [.Xcond cond args' s1 s2], eqs1)
  | .Xjumptable arg tbl => do
      let (arg', c1, eqs1) ← reload_var tospill eqs arg
      return (c1 ++ [.Xjumptable arg' tbl], eqs1)
  | .Xreturn _ => return ([instr], [])

/-- `Regalloc.spill_block`. -/
def spill_block (max_age max_num_eqs : Nat) (tospill : VSet) (pc : node) :
    block → Eqs → TempM (block × Eqs)
  | [], eqs => return ([], eqs)
  | instr :: blk', eqs => do
      let (c1, eqs1) ← spill_instr max_age max_num_eqs tospill eqs instr
      let (c2, eqs2) ← spill_block max_age max_num_eqs tospill pc blk' eqs1
      return (c1 ++ c2, eqs2)

private instance : Inhabited (TempM (PTree.t block)) :=
  ⟨fun st => (PTree.empty _, st)⟩

/-- `Regalloc.spill_function`.  The OCaml sets the globals `max_num_eqs`
    and `max_age` here; they are passed explicitly instead. -/
def spill_function (f : xfunction) (tospill : VSet) (round : Nat) :
    TempM xfunction :=
  let max_num_eqs := 3
  let max_age := if round ≤ 10 then 3 else if round ≤ 20 then 1 else 0
  transform_basic_blocks (spill_block max_age max_num_eqs tospill) [] f

/-! ## Generation of LTL from XTL

  Apply a register allocation to an XTL function, producing an LTL function.
  Fail with `Bad_LTL` if some pseudoregisters were mapped to stack locations
  while machine registers were expected, or in other words if spilling and
  reloading code must be inserted. -/

/-- The OCaml exception `Regalloc.Bad_LTL`, as an error message: it is
    caught in `regalloc` and turned into exactly this `Errors.Error`. -/
def Bad_LTL : Errmsg := msg "bad LTL after spilling"

/-- `Regalloc.mreg_of`. -/
def mreg_of (alloc : var → loc) (v : var) : Res mreg :=
  match alloc v with
  | .R mr => .ok mr
  | .S _ _ _ => .error Bad_LTL

/-- `Regalloc.mregs_of`. -/
def mregs_of (alloc : var → loc) (vl : List var) : Res (List mreg) :=
  vl.mapM (mreg_of alloc)

/-- `Regalloc.mros_of`. -/
def mros_of (alloc : var → loc) : Sum var Ident → Res (Sum mreg Ident)
  | .inl v => do return .inl (← mreg_of alloc v)
  | .inr id => return .inr id

/-- `AST.map_builtin_res` in the error monad (the OCaml one raises
    `Bad_LTL` through `mreg_of`). -/
def map_builtin_res_res (f : var → Res mreg) :
    BuiltinRes var → Res (BuiltinRes mreg)
  | .BR v => do return .BR (← f v)
  | .BR_none => return .BR_none
  | .BR_splitlong hi lo => do
      return .BR_splitlong (← map_builtin_res_res f hi) (← map_builtin_res_res f lo)

/-- `Regalloc.make_move`. -/
def make_move (src dst : loc) (k : List LTL.Instruction) :
    Res (List LTL.Instruction) :=
  match src, dst with
  | .R rsrc, .R rdst =>
      if rsrc = rdst then .ok k else .ok (.Lop .Omove [rsrc] rdst :: k)
  | .R rsrc, .S sl ofs ty => .ok (.Lsetstack rsrc sl ofs ty :: k)
  | .S sl ofs ty, .R rdst => .ok (.Lgetstack sl ofs ty rdst :: k)
  | .S sl1 ofs1 ty1, .S sl2 ofs2 ty2 =>
      if sl1 = sl2 && ofs1 = ofs2 && ty1 = ty2 then .ok k else .error Bad_LTL

/-- `Regalloc.parmove_status`. -/
inductive parmove_status : Type where
  | To_move
  | Being_moved
  | Moved
  deriving DecidableEq, Inhabited

/-- The mutable arrays of `Regalloc.make_parmove` (`src`, `status`) and its
    `code` accumulator (kept reversed, as in the OCaml). -/
structure ParmoveState : Type where
  src : Array loc
  status : Array parmove_status
  code : List LTL.Instruction
  deriving Inhabited

namespace Parmove

/-- `temp_for`: class 0 is integer, class 1 is float (`assert false`
    otherwise; `class_of_type`/`class_of_loc` never return anything else). -/
def temp_for (itmp ftmp : mreg) (cls : Nat) : mreg :=
  if cls = 1 then ftmp else itmp

/-- `add_move`. -/
def add_move (itmp ftmp : mreg) (s d : loc) (st : ParmoveState) : ParmoveState :=
  match s, d with
  | .R rs, .R rd => { st with code := .Lop .Omove [rs] rd :: st.code }
  | .R rs, .S sl ofs ty => { st with code := .Lsetstack rs sl ofs ty :: st.code }
  | .S sl ofs ty, .R rd => { st with code := .Lgetstack sl ofs ty rd :: st.code }
  | .S sls ofss tys, .S sld ofsd tyd =>
      let tmp := temp_for itmp ftmp (IRC.class_of_type tys)
      -- code will be reversed at the end
      { st with code := .Lsetstack tmp sld ofsd tyd ::
                        .Lgetstack sls ofss tys tmp :: st.code }

/-- Pending calls in the recursive `move_one`/`move_loop` traversal of
    `Regalloc.make_parmove`. -/
inductive Task : Type where
  | moveOne (i : Nat)
  | moveLoop (i : Nat) (remaining : List Nat)
  | finish (i : Nat)

/-- Conservative execution budget for one `move_one` traversal.  The two
    quadratic terms budget, respectively, loop tasks and trivial calls to
    identity moves; the remaining linear slack budgets entry and finish
    tasks.  Structural recursion in this budget is kernel checked, but its
    nonexhaustion is not stated as a theorem.  The zero-fuel case gives
    malformed direct calls a total fallback. -/
def fuel (n : Nat) : Nat :=
  2 * (n + 1) * (n + 3) + 1

/-- Execute the pending recursive calls of `Regalloc.make_parmove`.

    The task stack is the OCaml call stack made explicit: a `moveOne` task
    marks its source, runs the complete `moveLoop`, then executes `finish`;
    a recursive dependency is pushed ahead of the loop continuation. -/
def run (n : Nat) (dst : Array loc) (itmp ftmp : mreg) :
    Nat → List Task → ParmoveState → ParmoveState
  | 0, _, st => st
  | _ + 1, [], st => st
  | remainingFuel + 1, task :: tasks, st =>
      match task with
      | .moveOne i =>
          if st.src[i]! = dst[i]! then
            run n dst itmp ftmp remainingFuel tasks st
          else
            let st := { st with status := st.status.set! i .Being_moved }
            run n dst itmp ftmp remainingFuel
              (.moveLoop i (List.range n) :: .finish i :: tasks) st
      | .moveLoop _ [] =>
          run n dst itmp ftmp remainingFuel tasks st
      | .moveLoop i (j :: js) =>
          let tasks := .moveLoop i js :: tasks
          if st.src[j]! = dst[i]! then
            match st.status[j]! with
            | .To_move =>
                run n dst itmp ftmp remainingFuel (.moveOne j :: tasks) st
            | .Being_moved =>
                let tmp : loc :=
                  .R (temp_for itmp ftmp (IRC.class_of_loc st.src[j]!))
                let st := add_move itmp ftmp st.src[j]! tmp st
                let st := { st with src := st.src.set! j tmp }
                run n dst itmp ftmp remainingFuel tasks st
            | .Moved =>
                run n dst itmp ftmp remainingFuel tasks st
          else
            run n dst itmp ftmp remainingFuel tasks st
      | .finish i =>
          let st := add_move itmp ftmp st.src[i]! dst[i]! st
          let st := { st with status := st.status.set! i .Moved }
          run n dst itmp ftmp remainingFuel tasks st

/-- `move_one` of `Regalloc.make_parmove`. -/
def move_one (n : Nat) (dst : Array loc) (itmp ftmp : mreg) (i : Nat)
    (st : ParmoveState) : ParmoveState :=
  run n dst itmp ftmp (fuel n) [.moveOne i] st

/-- The `for j = 0 to n - 1` loop of `move_one`.  The public wrapper includes
    the supplied list length in its conservative execution budget. -/
def move_loop (n : Nat) (dst : Array loc) (itmp ftmp : mreg) (i : Nat)
    (js : List Nat) (st : ParmoveState) : ParmoveState :=
  run n dst itmp ftmp (fuel (n + js.length)) [.moveLoop i js] st

end Parmove

/-- `Regalloc.make_parmove`: sequentialize a parallel move.  Lists of
    different lengths (`assert false` in the OCaml) are truncated to the
    shorter one by `Array.size`. -/
def make_parmove (srcs dsts : List loc) (itmp ftmp : mreg)
    (k : List LTL.Instruction) : List LTL.Instruction :=
  let src := srcs.toArray
  let dst := dsts.toArray
  let n := min src.size dst.size
  let st0 : ParmoveState :=
    { src := src, status := Array.replicate n .To_move, code := [] }
  let st := (List.range n).foldl
    (fun st i => if st.status[i]! = .To_move
                 then Parmove.move_one n dst itmp ftmp i st else st) st0
  st.code.reverseAux k

-- An integer-register cycle is broken with the integer scratch register.
#guard make_parmove [.R .AX, .R .BX] [.R .BX, .R .AX] .CX .X2 [] =
  [.Lop .Omove [.AX] .CX, .Lop .Omove [.BX] .AX, .Lop .Omove [.CX] .BX]

-- A floating-register cycle is broken with the floating scratch register.
#guard make_parmove [.R .X0, .R .X1] [.R .X1, .R .X0] .CX .X2 [] =
  [.Lop .Omove [.X0] .X2, .Lop .Omove [.X1] .X0, .Lop .Omove [.X2] .X1]

-- A long dependency chain is emitted tail-first, matching the recursive
-- source traversal rather than the input order.
#guard make_parmove
    [.R .AX, .R .BX, .R .CX, .R .DX, .R .SI, .R .DI]
    [.R .BX, .R .CX, .R .DX, .R .SI, .R .DI, .R .R8] .R9 .X2 [] =
  [.Lop .Omove [.DI] .R8, .Lop .Omove [.SI] .DI,
   .Lop .Omove [.DX] .SI, .Lop .Omove [.CX] .DX,
   .Lop .Omove [.BX] .CX, .Lop .Omove [.AX] .BX]

-- Identity moves remain pending when revisited through duplicate destinations,
-- but emit no code; the nonidentity moves retain source order.
#guard make_parmove [.R .AX, .R .BX, .R .CX]
    [.R .AX, .R .AX, .R .AX] .DX .X2 [] =
  [.Lop .Omove [.BX] .AX, .Lop .Omove [.CX] .AX]

/-- `Regalloc.transl_instr`. -/
def transl_instr (alloc : var → loc) (instr : Instruction)
    (k : List LTL.Instruction) : Res (List LTL.Instruction) :=
  match instr with
  | .Xmove src dst | .Xreload src dst | .Xspill src dst =>
      make_move (alloc src) (alloc dst) k
  | .Xparmove srcs dsts itmp ftmp => do
      return make_parmove (srcs.map alloc) (dsts.map alloc)
        (← mreg_of alloc itmp) (← mreg_of alloc ftmp) k
  | .Xop op args res => do
      let rargs ← mregs_of alloc args
      let rres ← mreg_of alloc res
      match is_two_address op rargs with
      | none => return .Lop op rargs rres :: k
      | some (rarg1, rargl) =>
          if rarg1 = rres then
            return .Lop op rargs rres :: k
          else
            return .Lop .Omove [rarg1] rres :: .Lop op (rres :: rargl) rres :: k
  | .Xload chunk addr args dst => do
      return .Lload chunk addr (← mregs_of alloc args) (← mreg_of alloc dst) :: k
  | .Xstore chunk addr args src => do
      return .Lstore chunk addr (← mregs_of alloc args) (← mreg_of alloc src) :: k
  | .Xcall sg vos _ _ => do
      return .Lcall sg (← mros_of alloc vos) :: k
  | .Xtailcall sg vos _ => do
      return [.Ltailcall sg (← mros_of alloc vos)]
  | .Xbuiltin ef args res => do
      return .Lbuiltin ef (args.map (map_builtin_arg alloc))
        (← map_builtin_res_res (mreg_of alloc) res) :: k
  | .Xbranch s => return [.Lbranch s]
  | .Xcond cond args s1 s2 => do
      return [.Lcond cond (← mregs_of alloc args) s1 s2]
  | .Xjumptable arg tbl => do
      return [.Ljumptable (← mreg_of alloc arg) tbl]
  | .Xreturn _ => return [.Lreturn]

/-- `Regalloc.transl_block`. -/
def transl_block (alloc : var → loc) : block → Res (List LTL.Instruction)
  | [] => return []
  | instr :: blk' => do transl_instr alloc instr (← transl_block alloc blk')

/-- `Regalloc.transl_function`. -/
def transl_function (fn : xfunction) (alloc : var → loc) : Res LTL.Function := do
  return { fn_sig := fn.fn_sig,
           fn_stacksize := fn.fn_stacksize,
           fn_entrypoint := fn.fn_entrypoint,
           fn_code := ← mapCodeM (transl_block alloc) fn.fn_code }

/-! ## All together -/

/-- The monad of the allocator's driver: the fresh-temporary supply of
    `XTL.TempM` on top of the error monad `Res`, which plays the role of the
    OCaml exceptions `Timeout` and `Bad_LTL`. -/
abbrev RM := StateT XTL.TempState Res

/-- Run a temporary-allocating computation in `RM`. -/
def liftT (x : TempM α) : RM α := fun st => .ok (Id.run (x.run st))

/-- Run an `Errors.res` computation in `RM`. -/
def liftR (r : Res α) : RM α := fun st => do return (← r, st)

/-- Raise an `Errors.Error`. -/
def rmError (e : Errmsg) : RM α := fun _ => .error e

/-- The OCaml exception `Regalloc.Timeout`, as the error message `regalloc`
    turns it into. -/
def Timeout : Errmsg := msg "spilling fails to converge"

/-- `Regalloc.success`: the candidate allocation is good, emit LTL.  (The
    OCaml also dumps the result when `-dalloctrace` is given.) -/
def success (f : xfunction) (alloc : var → loc) : Res LTL.Function :=
  transl_function f alloc

/-- `Regalloc.more_rounds`: insert spill and reload code for the variables
    of `ts` and try again.  `fuel` mirrors the `count >= 40` bound: `count`
    grows by one per round, so the fuel never runs out first. -/
def more_rounds : Nat → xfunction → VSet → Nat → RM LTL.Function
  | 0, _, _, _ => rmError Timeout
  | fuel + 1, f, ts, count =>
      if count ≥ 40 then rmError Timeout else do
        let f' ← liftT (spill_function f ts count)
        let liveness ← liftR (liveness_analysis f')
        let graph := coloring_graph IRC.defaultConfig f' liveness
        let alloc := IRC.location_of_var graph
        let ts' := tospill_function f' alloc
        if VSet.is_empty ts' then
          liftR (success f' alloc)
        else
          -- note: the next round restarts from the *original* `f`, with the
          -- accumulated set of variables to spill
          more_rounds fuel f (VSet.union ts ts') (count + 1)

/-- `Regalloc.first_round`. -/
def first_round (f : xfunction) (liveness : PMap.t VSet) : RM LTL.Function :=
  let graph := coloring_graph IRC.defaultConfig f liveness
  let alloc := IRC.location_of_var graph
  let ts := tospill_function f alloc
  if VSet.is_empty ts then liftR (success f alloc) else more_rounds 40 f ts 1

/-- The body of `Regalloc.regalloc`, in `RM`. -/
def regalloc_aux (f : RTL.Function) : RM LTL.Function := do
  let _ ← liftT reset_temps
  let f1 ← liftT (Splitting.rename_function f)
  match RTLtyping.type_function f1 with
  | .error m => rmError (.MSG "RTL code after splitting is ill-typed:" :: m)
  | .ok tyenv => do
      let f2 ← liftT (function_of_RTL_function f1 tyenv)
      let liveness ← liftR (liveness_analysis f2)
      let f3 := dead_code_elimination f2 liveness
      first_round f3 liveness

/-- `Regalloc.regalloc`: the register allocator proper.  The OCaml
    `Type_error_at pc` handler has no counterpart: `XTL.type_function` is
    never called from this file (it is a debugging aid used by the tracing
    code; the pure trace replay below does not add that extra check). -/
def regalloc (f : RTL.Function) : Res LTL.Function :=
  match (regalloc_aux f).run XTL.initTemps with
  | .ok (tf, _) => .ok tf
  | .error e => .error e

/-- Configured spilling rounds.  This is intentionally separate from the
    legacy driver so its validator-facing default path remains unchanged. -/
def more_rounds_with_config (config : IRC.Config) :
    Nat → xfunction → VSet → Nat → RM LTL.Function
  | 0, _, _, _ => rmError Timeout
  | fuel + 1, f, ts, count =>
      if count ≥ 40 then rmError Timeout else do
        let f' ← liftT (spill_function f ts count)
        let liveness ← liftR (liveness_analysis f')
        let graph := coloring_graph config f' liveness
        let alloc := IRC.location_of_var graph
        let ts' := tospill_function f' alloc
        if VSet.is_empty ts' then
          liftR (success f' alloc)
        else
          more_rounds_with_config config fuel f (VSet.union ts ts') (count + 1)

/-- Configured first allocation round. -/
def first_round_with_config (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) : RM LTL.Function :=
  let graph := coloring_graph config f liveness
  let alloc := IRC.location_of_var graph
  let ts := tospill_function f alloc
  if VSet.is_empty ts then
    liftR (success f alloc)
  else
    more_rounds_with_config config 40 f ts 1

/-- Configured allocator body, exposing IRC's reserved-register boundary. -/
def regalloc_aux_with_config (config : IRC.Config) (f : RTL.Function) :
    RM LTL.Function := do
  let _ ← liftT reset_temps
  let f1 ← liftT (Splitting.rename_function f)
  match RTLtyping.type_function f1 with
  | .error m => rmError (.MSG "RTL code after splitting is ill-typed:" :: m)
  | .ok tyenv => do
      let f2 ← liftT (function_of_RTL_function f1 tyenv)
      let liveness ← liftR (liveness_analysis f2)
      let f3 := dead_code_elimination f2 liveness
      first_round_with_config config f3 liveness

/-- Run allocation with explicit IRC configuration.  The default configuration
    dispatches to `regalloc` itself for exact legacy compatibility. -/
def regalloc_with_config (config : IRC.Config) (f : RTL.Function) :
    Res LTL.Function :=
  if config = IRC.defaultConfig then
    regalloc f
  else
    match (regalloc_aux_with_config config f).run XTL.initTemps with
    | .ok (tf, _) => .ok tf
    | .error e => .error e

/-- Empty IRC configuration preserves the legacy allocator result exactly. -/
theorem regalloc_with_config_default (f : RTL.Function) :
    regalloc_with_config IRC.defaultConfig f = regalloc f := by
  simp [regalloc_with_config]

/-! ## Optional allocation trace

  CompCert's `-dalloctrace` writes the intermediate XTL and candidate LTL
  functions to a formatter while allocation runs.  The API below exposes the
  same source-shaped dump as data.  Traced allocation is a single allocator run:
  every colouring used to render the trace is also the colouring used to produce
  the returned candidate. -/

/-- The last allocator boundary reached by a traced run.  Failure stages are
    explicit because a source-shaped dump can legitimately be empty when RTL
    typing or initial liveness fails. -/
inductive AllocationTraceStage : Type where
  | disabled
  | rtlTyping
  | initialLiveness
  | spill (round : Nat)
  | spillLiveness (round : Nat)
  | ltlTranslation
  | complete
  deriving Repr, DecidableEq

/-- Result of `regalloc_with_trace`: the configured allocator result and an
    optional source-shaped `-dalloctrace` dump, plus the exact last stage. -/
structure AllocationTraceResult where
  result : Res LTL.Function
  trace : Option String
  stage : AllocationTraceStage

/-- Private state threaded through a single traced allocator run. -/
private structure AllocationTraceState where
  temps : XTL.TempState
  output : String := ""

/-- Internal completion record.  Unlike `StateT _ Res`, it retains partial
    trace output when allocation returns an error. -/
private structure AllocationTraceRun where
  result : Res LTL.Function
  state : AllocationTraceState
  stage : AllocationTraceStage

/-- Default pure spelling for atoms in allocation traces. -/
private def allocationTraceAtom (id : Ident) : String :=
  "$" ++ toString id.toNat

/-- Append text to the pure allocation-trace state. -/
private def appendAllocationTrace (state : AllocationTraceState) (text : String) :
    AllocationTraceState :=
  { state with output := state.output ++ text }

/-- Source `spill_costs` trace listing pseudoregisters with infinite cost. -/
private def unspillableAllocationTrace (costs : Costs) : String :=
  let vars := (PTree.elements costs).foldl (fun output entry =>
    let (r, stats) := entry
    if stats.cost = IRC.max_int then output ++ s!"x{r.toNat} " else output) ""
  "------------------ Unspillable variables --------------\n\n" ++
    vars ++ "\n\n"

/-- Render the source's `VSet.iter PrintXTL.var` spill remainder. -/
private def remainingSpillTrace (vars : VSet) : String :=
  vars.elements.foldl (fun output v => output ++ PrintXTL.var v ++ " ") ""

/-- Render the source's synthetic candidate function named `f`, while leaving
    atom spellings inside the function under the existing LTL formatter. -/
private def candidateAllocationTrace (f : LTL.Function) : String :=
  let rendered := PrintLTL.print_function allocationTraceAtom .xH f
  "f" ++ rendered.drop (allocationTraceAtom (.xH)).length

/-- Source `success` trace boundary; failed LTL translation emits no candidate. -/
private def traceAllocationSuccess (f : xfunction) (alloc : var → loc)
    (state : AllocationTraceState) : AllocationTraceRun :=
  match success f alloc with
  | .error error =>
      { result := .error error, state := state, stage := .ltlTranslation }
  | .ok candidate =>
      { result := .ok candidate
        state := appendAllocationTrace state
          ("-------------- Candidate allocation\n\n" ++
            candidateAllocationTrace candidate)
        stage := .complete }

/-- Compute spill costs and colouring once, appending the diagnostic view of
    the same costs before returning the colouring used by allocation. -/
private def traceFindColoring (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) (state : AllocationTraceState) :
    (var → loc) × AllocationTraceState :=
  let costs := spill_cost_table f
  let state := appendAllocationTrace state (unspillableAllocationTrace costs)
  let graph := coloring_graph_with_costs config f liveness costs
  (IRC.location_of_var graph, state)

/-- Source `more_rounds` trace boundaries, with the same forty-round limit. -/
private def traceMoreAllocationRounds (config : IRC.Config) :
    Nat → xfunction → VSet → Nat → AllocationTraceState → AllocationTraceRun
  | 0, _, _, count, state =>
      { result := .error Timeout, state := state, stage := .spill count }
  | fuel + 1, f, tospill, count, state =>
      if count ≥ 40 then
        { result := .error Timeout, state := state, stage := .spill count }
      else
        let (f', temps) := Id.run ((spill_function f tospill count).run state.temps)
        let state := { state with temps := temps }
        match liveness_analysis f' with
        | .error error =>
            { result := .error error, state := state,
              stage := .spillLiveness count }
        | .ok liveness =>
            let (alloc, state) := traceFindColoring config f' liveness state
            let state := appendAllocationTrace state
              (s!"-------------- After register allocation (round {count})\n\n" ++
                PrintXTL.print_function f' (some alloc) (some liveness)
                  allocationTraceAtom)
            let remaining := tospill_function f' alloc
            if VSet.is_empty remaining then
              traceAllocationSuccess f' alloc state
            else
              let state := appendAllocationTrace state
                ("--- Remain to be spilled:\n" ++ remainingSpillTrace remaining ++
                  "\n\n")
              traceMoreAllocationRounds config fuel f
                (VSet.union tospill remaining) (count + 1) state

/-- Source `first_round` trace boundaries. -/
private def traceFirstAllocationRound (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) (state : AllocationTraceState) :
    AllocationTraceRun :=
  let (alloc, state) := traceFindColoring config f liveness state
  let state := appendAllocationTrace state
    ("-------------- After initial register allocation\n\n" ++
      PrintXTL.print_function f (some alloc) (some liveness) allocationTraceAtom)
  let tospill := tospill_function f alloc
  if VSet.is_empty tospill then
    traceAllocationSuccess f alloc state
  else
    traceMoreAllocationRounds config 40 f tospill 1 state

/-- Run allocation once while collecting the source `-dalloctrace` text. -/
private def runAllocationWithTrace (config : IRC.Config)
    (f : RTL.Function) : AllocationTraceRun :=
  let (_, temps) := Id.run (reset_temps.run XTL.initTemps)
  let (f1, temps) := Id.run ((Splitting.rename_function f).run temps)
  match RTLtyping.type_function f1 with
  | .error messages =>
      { result := .error (.MSG "RTL code after splitting is ill-typed:" :: messages)
        state := { temps := temps }
        stage := .rtlTyping }
  | .ok tyenv =>
      let (f2, temps) := Id.run ((function_of_RTL_function f1 tyenv).run temps)
      match liveness_analysis f2 with
      | .error error =>
          { result := .error error
            state := { temps := temps }
            stage := .initialLiveness }
      | .ok liveness =>
          let f3 := dead_code_elimination f2 liveness
          let state : AllocationTraceState :=
            { temps := temps
              output := "-------------- Initial XTL\n\n" ++
                PrintXTL.print_function f3 (atom := allocationTraceAtom) }
          traceFirstAllocationRound config f3 liveness state

/-- Run register allocation and optionally return the source-shaped
    `-dalloctrace` text.  `config` exposes IRC's reserved-register boundary;
    with tracing disabled, the established allocator path is used. -/
def regalloc_with_trace (f : RTL.Function) (emitTrace : Bool := true)
    (config : IRC.Config := IRC.defaultConfig) : AllocationTraceResult :=
  if emitTrace then
    let run := runAllocationWithTrace config f
    { result := run.result, trace := some run.state.output, stage := run.stage }
  else
    { result := regalloc_with_config config f, trace := none,
      stage := .disabled }

/-- Disabling trace collection preserves the configured allocator result by
    definition and performs no traced allocation run. -/
theorem regalloc_with_trace_disabled_result (f : RTL.Function)
    (config : IRC.Config) :
    (regalloc_with_trace f false config).result =
      regalloc_with_config config f := rfl

/-! ### Erasing allocator tracing

The configured path contains a special case for the original allocator.
Relate that path to the uniform configured implementation first. Then erase
each traced round, keeping the temporary supply and discarding only text. -/

private theorem default_rounds (fuel : Nat) (f : xfunction) (ts : VSet) (n : Nat) :
    more_rounds_with_config IRC.defaultConfig fuel f ts n =
      more_rounds fuel f ts n := by
  induction fuel generalizing ts n with
  | zero => rfl
  | succ fuel ih =>
    simp only [more_rounds_with_config, more_rounds, ih]

private theorem default_first_round (f : xfunction) (liveness : PMap.t VSet) :
    first_round_with_config IRC.defaultConfig f liveness = first_round f liveness := by
  simp only [first_round_with_config, first_round, default_rounds]

/-- The special default allocator dispatch has the same result as the uniform
    configured algorithm, including errors from typing and all spill rounds. -/
theorem regalloc_with_config_eq (config : IRC.Config) (f : RTL.Function) :
    regalloc_with_config config f =
      (match (regalloc_aux_with_config config f).run XTL.initTemps with
       | .ok (tf, _) => .ok tf
       | .error e => .error e) := by
  unfold regalloc_with_config
  split
  next h =>
    subst config
    simp only [regalloc, regalloc_aux, regalloc_aux_with_config, default_first_round]
  · rfl

private def candidateOnly (m : RM LTL.Function) (s : XTL.TempState) : Res LTL.Function :=
  match m.run s with
  | .ok (tf, _) => .ok tf
  | .error e => .error e

private theorem candidate_liftT (action : TempM α) (next : α → RM LTL.Function)
    (s : XTL.TempState) :
    candidateOnly (liftT action >>= next) s =
      candidateOnly (next (Id.run (action.run s)).1) (Id.run (action.run s)).2 := rfl

private theorem candidate_liftR (result : Res α) (next : α → RM LTL.Function)
    (s : XTL.TempState) :
    candidateOnly (liftR result >>= next) s =
      (match result with
       | .ok a => candidateOnly (next a) s
       | .error msg => .error msg) := by
  cases result <;> rfl

private theorem trace_success (f : xfunction) (alloc : var → loc)
    (state : AllocationTraceState) :
    (traceAllocationSuccess f alloc state).result =
      candidateOnly (liftR (success f alloc)) state.temps := by
  unfold traceAllocationSuccess
  cases success f alloc <;> rfl

private theorem trace_rounds (config : IRC.Config) (fuel : Nat) (f : xfunction)
    (ts : VSet) (n : Nat) (state : AllocationTraceState) :
    (traceMoreAllocationRounds config fuel f ts n state).result =
      candidateOnly (more_rounds_with_config config fuel f ts n) state.temps := by
  induction fuel generalizing ts n state with
  | zero => rfl
  | succ fuel ih =>
    rw [traceMoreAllocationRounds, more_rounds_with_config]
    by_cases h : n ≥ 40
    · rw [if_pos h, if_pos h]
      rfl
    rw [if_neg h, if_neg h]
    simp only [candidate_liftT, candidate_liftR, traceFindColoring, coloring_graph]
    split
    · rename_i he
      rw [he]
    rename_i hl
    simp only [hl]
    split
    · rw [trace_success]
      rfl
    · rw [ih]
      rfl

private theorem trace_first_round (config : IRC.Config) (f : xfunction)
    (liveness : PMap.t VSet) (state : AllocationTraceState) :
    (traceFirstAllocationRound config f liveness state).result =
      candidateOnly (first_round_with_config config f liveness) state.temps := by
  simp only [traceFirstAllocationRound, first_round_with_config,
    traceFindColoring, coloring_graph]
  split
  · rw [trace_success]
    rfl
  · rw [trace_rounds]
    rfl

/-- Both settings of `-dalloctrace` produce exactly the configured candidate
    or the same error. No assumption about success of graph coloring, the
    number of spill rounds, or validity of the candidate is used. -/
theorem regalloc_with_trace_result (f : RTL.Function) (emitTrace : Bool)
    (config : IRC.Config) :
    (regalloc_with_trace f emitTrace config).result =
      regalloc_with_config config f := by
  cases emitTrace with
  | false => rfl
  | true =>
    rw [regalloc_with_config_eq]
    change (runAllocationWithTrace config f).result =
      candidateOnly (regalloc_aux_with_config config f) XTL.initTemps
    simp only [runAllocationWithTrace, regalloc_aux_with_config, candidate_liftT]
    split
    · rfl
    simp only [candidate_liftT, candidate_liftR]
    split
    · rename_i he
      rw [he]
    · rename_i hl
      rw [hl, trace_first_round]

/-- The instance the verified validator `Allocation.transf_function` runs
    on: `Allocation.check_function` rejects a wrong allocation, so nothing
    above depends on the correctness of this file. -/
instance : Allocation.RegallocOracle := ⟨regalloc⟩

/-! ## Tests

  Two hand-built RTL functions run through `regalloc` and through the
  verified validator `Allocation.transf_function` (= `regalloc` followed by
  `Allocation.check_function`), which is the only thing that makes the
  output of this file trustworthy.  `#eval` uses the compiler, so the
  `_root_.Float` spill costs of `IRC` evaluate; `#guard_msgs` turns each
  `#eval` into a regression check. -/

section Tests

/-- Positive literal, for readability of the test CFGs. -/
private def pos (n : Nat) : Pos := Pos.ofNat n

/-- `int test_f(int x) { return x; }`, compiled to
    `2: x1 := x0; goto 1` / `1: return x1`. -/
private def test_f : RTL.Function :=
  { fn_sig := { sig_args := [.Xint], sig_res := .Xint, sig_cc := cc_default },
    fn_params := [pos 2],
    fn_stacksize := 0,
    fn_code :=
      PTree.set (pos 2)
          (RTL.Instruction.Iop .Omove [pos 2] (pos 3) (pos 1))
        (PTree.set (pos 1)
          (RTL.Instruction.Ireturn (some (pos 3))) (PTree.empty _)),
    fn_entrypoint := pos 2 }

/-- `int test_g(int x, int y) { if (x == y) return x * y; else return x; }`.
    `Omul` is a two-address operation, so this exercises `is_two_address`
    both in `add_interfs_instr` and in `transl_instr`. -/
private def test_g : RTL.Function :=
  { fn_sig := { sig_args := [.Xint, .Xint], sig_res := .Xint,
                sig_cc := cc_default },
    fn_params := [pos 1, pos 2],
    fn_stacksize := 0,
    fn_code :=
      PTree.set (pos 5)
          (RTL.Instruction.Icond (.Ccomp .Ceq) [pos 1, pos 2] (pos 4) (pos 3))
        (PTree.set (pos 4)
            (RTL.Instruction.Iop .Omul [pos 1, pos 2] (pos 3) (pos 2))
          (PTree.set (pos 3)
              (RTL.Instruction.Iop .Omove [pos 1] (pos 3) (pos 2))
            (PTree.set (pos 2)
              (RTL.Instruction.Ireturn (some (pos 3))) (PTree.empty _)))),
    fn_entrypoint := pos 5 }

/-- A parameter typed as float but returned from an integer-returning function,
    rejected at the post-splitting RTL typing boundary. -/
private def test_ill_typed : RTL.Function :=
  { fn_sig := { sig_args := [.Xfloat], sig_res := .Xint,
                sig_cc := cc_default },
    fn_params := [pos 1],
    fn_stacksize := 0,
    fn_code := PTree.set (pos 1)
      (RTL.Instruction.Ireturn (some (pos 1))) (PTree.empty _),
    fn_entrypoint := pos 1 }

/-- Report of one allocation: how many LTL blocks came out, and whether the
    verified validator accepted them. -/
private def test_report (f : RTL.Function) : String :=
  match regalloc f with
  | .error e => s!"regalloc failed: {repr e}"
  | .ok tf =>
      let n := (PTree.elements tf.fn_code).length
      match Allocation.transf_function f with
      | .error e => s!"{n} blocks, validator rejected: {repr e}"
      | .ok _ => s!"{n} blocks, validator ok"

/-- info: "3 blocks, validator ok" -/
#guard_msgs in
#eval test_report test_f

/-- info: "5 blocks, validator ok" -/
#guard_msgs in
#eval test_report test_g

/-- Extract source-style section headings from an optional allocation trace. -/
private def trace_headings (result : AllocationTraceResult) : List String :=
  match result.trace with
  | none => []
  | some trace => (trace.splitOn "\n").filter (fun line => line.startsWith "---")

#guard (regalloc_with_trace test_f false).trace = none

#guard (regalloc_with_trace test_f false).stage = .disabled

#guard trace_headings (regalloc_with_trace test_f) =
  ["-------------- Initial XTL",
   "------------------ Unspillable variables --------------",
   "-------------- After initial register allocation",
   "-------------- Candidate allocation"]

#guard (regalloc_with_trace test_f).stage = .complete

/-- XTL instruction lines carrying allocation annotations. -/
private def allocated_trace_lines (result : AllocationTraceResult) : List String :=
  match result.trace with
  | none => []
  | some trace =>
      (trace.splitOn "\n").filter (fun line : String =>
        line.startsWith "    " && line.contains '{')

/-- Whether a configured allocator result passes the verified checker. -/
private def validator_accepts (f : RTL.Function)
    (result : AllocationTraceResult) : Bool :=
  match RTLtyping.type_function f, result.result with
  | .ok env, .ok allocated =>
      match Allocation.check_function f allocated env with
      | .ok _ => true
      | .error _ => false
  | _, _ => false

#guard allocated_trace_lines (regalloc_with_trace test_f
    (config := { reserved_registers := [.DI] })) =
  ["    3:\tx2{EAX} = EDI; ",
   "    2:\tx1{EAX} = x2{EAX}; ",
   "    1:\tEAX = x1{EAX}; return EAX"]

#guard validator_accepts test_f (regalloc_with_trace test_f)

#guard validator_accepts test_f (regalloc_with_trace test_f
  (config := { reserved_registers := [.DI] }))

/-- Enabled tracing must return the same concrete candidate or error as the
    established configured allocator path. -/
private def traced_result_agrees (f : RTL.Function) (config : IRC.Config) : Bool :=
  match (regalloc_with_trace f true config).result,
      regalloc_with_config config f with
  | .ok traced, .ok established =>
      candidateAllocationTrace traced == candidateAllocationTrace established
  | .error traced, .error established =>
      toString (repr traced) == toString (repr established)
  | _, _ => false

#guard traced_result_agrees test_f IRC.defaultConfig

#guard traced_result_agrees test_f { reserved_registers := [.DI] }

#guard traced_result_agrees test_ill_typed IRC.defaultConfig

#guard (regalloc_with_trace test_ill_typed).stage = .rtlTyping

#guard (regalloc_with_trace test_ill_typed).trace = some ""

end Tests

-- The driver consumes `regalloc_with_trace` only for `-dalloctrace`; the
-- returned candidate still crosses `Allocation.check_function`.

end Regalloc
end LCC
