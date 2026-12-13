/- ARM post-simulation lowering, after arm/Asmexpand.ml. Literal pool
   placement is deferred to assembly output. -/
import LCC.ARM.ExpandBuiltins
import LCC.ARM.Fixup

namespace LCC.ARM.Asmexpand
open Asm Instruction Ireg ShiftOp

def frameExtra (sg : Signature) : Int := if sg.sig_cc.cc_vararg.isSome then 16 else 0

def validFrame (sg : Signature) (sz : Int) (ofs : Ptrofs) : Prop :=
  I32.unsigned ofs + 4 ≤ sz ∧ sz + frameExtra sg ≤ I32.max_unsigned

instance (sg : Signature) (sz : Int) (ofs : Ptrofs) : Decidable (validFrame sg sz ofs) := by
  unfold validFrame
  infer_instance

def allocate (cfg : Config) (sg : Signature) (sz : Int) (ofs : Ptrofs) : Res Code :=
  if validFrame sg sz ofs then
    let n := I32.repr sz
    let save := if sg.sig_cc.cc_vararg.isSome then
      [Ppush [IR0,IR1,IR2,IR3], Pcfi_adjust 16] else []
    let sub (k : Int32) := addImmediate cfg IR13 IR13 (-k)
    let body := if I32.unsigned ofs ≥ 4096 then
      sub (n - (ofs+4)) ++ [Ppush [IR12]] ++ sub ofs ++ [Pcfi_adjust n]
    else sub n ++ [Pcfi_adjust n, Pstr IR12 IR13 (SOimm ofs)]
    .ok (Pmov IR12 (SOreg IR13) :: save ++ body)
  else .error (msg "invalid ARM stack frame")

def release (cfg : Config) (sg : Signature) (sz : Int) (ofs : Ptrofs) : Res Code :=
  if validFrame sg sz ofs then
    let n := I32.repr (sz + frameExtra sg)
    if Asmgen.is_immed_arith cfg n then .ok (addImmediate cfg IR13 IR13 n)
    else if I32.unsigned ofs ≥ 4096 then
      .ok (addImmediate cfg IR13 IR13 ofs ++ [Pldr IR13 IR13 (SOimm 0)])
    else .ok [Pldr IR13 IR13 (SOimm ofs)]
  else .error (msg "invalid ARM stack frame")

/-- Reserve two labels per instruction. Even a reference without a label
    definition must not become a jump into a newly introduced loop. -/
def labelBound : Instruction → Nat
  | .Plabel l | .Pb l | .Pbc _ l | .Pbne l => l.toNat
  | .Pbtbl _ tbl => (tbl.map Pos.toNat).foldr max 0
  | _ => 0

def fresh (code : Code) : Pos := Pos.ofNat2 ((code.map labelBound).foldr max 0 + 1)

def expand_instruction (cfg : Config) (sg : Signature) (stack : Int32) (lbl : Pos)
    (i : Instruction) : Res Code :=
  match i with
  | .Pallocframe sz ofs => allocate cfg sg sz ofs
  | .Pfreeframe sz ofs => release cfg sg sz ofs
  | .Pbuiltin ef args res => expandBuiltin cfg sg stack lbl ef args res
  | .Pbsymb _ s => .ok (fixup_arguments cfg .outgoing s ++ [i])
  | .Pbreg r s =>
    let moves := if r = IR14 then fixup_result cfg .outgoing s else fixup_arguments cfg .outgoing s
    .ok (moves ++ [i])
  | .Pblreg _ s | .Pblsymb _ s =>
    .ok (fixup_arguments cfg .outgoing s ++ [i] ++ fixup_result cfg .incoming s)
  | _ => .ok [i]

def stackAfter (stack : Int32) : Instruction → Int32
  | .Pallocframe sz _ => I32.repr sz
  | _ => stack

def expand_code (cfg : Config) (sg : Signature) : Code → Int32 → Pos → Res Code
  | [], _, _ => .ok []
  | i :: code, stack, lbl => do
    let c ← expand_instruction cfg sg stack lbl i
    let k ← expand_code cfg sg code (stackAfter stack i) lbl.succ.succ
    return c ++ k

def expand_function (cfg : Config) (f : Asm.Function) : Res Asm.Function := do
  let body ← expand_code cfg f.fn_sig f.fn_code 0 (fresh f.fn_code)
  return ⟨f.fn_sig, fixup_arguments cfg .incoming f.fn_sig ++ body⟩

def expand_fundef (cfg : Config) : Asm.Fundef → Res Asm.Fundef :=
  transf_partial_fundef (expand_function cfg)

def expand_globdef (cfg : Config) :
    Ident × Globdef Asm.Fundef Unit → Res (Ident × Globdef Asm.Fundef Unit)
  | (id, .Gfun f) =>
    match expand_fundef cfg f with
    | .ok tf => .ok (id, .Gfun tf)
    | .error m => .error (.MSG "In function " :: .CTX id :: .MSG ": " :: m)
  | (id, .Gvar v) => .ok (id, .Gvar v)

def expand_program (cfg : Config) (p : Asm.Program) : Res Asm.Program := do
  let gl ← Res.mmap (expand_globdef cfg) p.prog_defs
  return ⟨gl, p.prog_public, p.prog_main⟩

private theorem max_ge {n : Nat} {xs : List Nat} (hn : n ∈ xs) : n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases hn
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hn with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem fresh_above (code : Code) (i : Instruction) (hi : i ∈ code) :
    labelBound i < (fresh code).toNat := by
  rw [fresh, Pos.toNat_ofNat2 _ (by omega)]
  exact Nat.lt_succ_of_le (max_ge (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem fresh_table (code : Code) (r : Ireg) (tbl : List Pos) (l : Pos)
    (hi : Pbtbl r tbl ∈ code) (hl : l ∈ tbl) : l.toNat < (fresh code).toNat :=
  Nat.lt_of_le_of_lt (max_ge (List.mem_map.mpr ⟨l,hl,rfl⟩)) (fresh_above _ _ hi)

theorem expand_function_inv {cfg : Config} {f tf : Asm.Function}
    (h : expand_function cfg f = .ok tf) :
    tf.fn_sig = f.fn_sig ∧ ∃ body, expand_code cfg f.fn_sig f.fn_code 0 (fresh f.fn_code) =
      .ok body ∧ tf.fn_code = fixup_arguments cfg .incoming f.fn_sig ++ body := by
  unfold expand_function at h
  obtain ⟨body,hb,he⟩ := Res.bind_inversion h
  cases he
  exact ⟨rfl,body,hb,rfl⟩

theorem expand_program_inv {cfg : Config} {p tp : Asm.Program}
    (h : expand_program cfg p = .ok tp) :
    tp.prog_main = p.prog_main ∧ tp.prog_public = p.prog_public ∧
    ListForall2 (fun a b => expand_globdef cfg a = .ok b) p.prog_defs tp.prog_defs := by
  unfold expand_program at h
  obtain ⟨gl,hg,he⟩ := Res.bind_inversion h
  cases he
  exact ⟨rfl,rfl,Res.mmap_inversion _ hg⟩

end LCC.ARM.Asmexpand
