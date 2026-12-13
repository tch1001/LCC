/-
  Integer conditional moves from powerpc/Asmexpand.ml. The Freescale EREF
  variant uses isel. The portable path obtains a mask from a C _Bool.
-/
import LCC.PowerPC.Encoding
import LCC.PowerPC.Leafproof

namespace LCC.PowerPC.Select

open Asm Encoding

inductive Instr where
  | base (i : Asm.Instruction)
  | cmpwiZero (a : GPR)
  | iselEq (d a b : GPR)
  deriving Repr, DecidableEq

/-- CR0.EQ and low GPR words suffice for these sequences. Compare uses a
    word even when the registers have 64 bits. isel's RA=0 denotes zero. -/
structure State where
  regs : Regset
  eq : Bool

def exec (s : State) (i : Instr) : State :=
  match i with
  | .base ins =>
    let rs := Asm.exec s.regs ins
    let eq := match ins with
      | .Pandi_ d _ _ | .X .Pand_ d _ _ => I32.eq (rs d) I32.zero
      | _ => s.eq
    ⟨rs, eq⟩
  | .cmpwiZero a => ⟨s.regs, I32.eq (s.regs a) I32.zero⟩
  | .iselEq d a b =>
    let yes := if a = 0 then I32.zero else s.regs a
    ⟨Asm.set s.regs d (if s.eq then yes else s.regs b), s.eq⟩

def lower (c : Config) : List Instr :=
  if Archi.eref c then [.cmpwiZero 3, .iselEq 3 5 4]
  else [.base (.Psubfic 0 3 0), .base (.X .Pand_ 3 4 0),
        .base (.X .Pandc 0 5 0), .base (.X .Por 3 3 0)]

def encode : Instr → Int32
  | .base i => Encoding.encode i
  | .cmpwiZero a => dform 11 0 a 0
  | .iselEq d a b => xform d a b 0x09e

def decode (c : Config) (n : Int32) : Option Instr :=
  let (op, tail) := fields 6 26 n
  let (x, tail) := fields 5 21 tail
  let (y, imm) := fields 5 16 tail
  let (z,xo) := fields 5 11 imm
  if op = 11 ∧ x = 0 ∧ imm = 0 then some (.cmpwiZero y)
  else if op = 31 ∧ xo = 0x09e ∧ Archi.eref c then some (.iselEq x y z)
  else (Encoding.decode n).map Instr.base

def emit (c : Config) : List Byte :=
  ((lower c).map Select.encode ++ [blr]).flatMap bytes

def runBytes (c : Config) (image : List Byte) (s : State) : Option Regset :=
  (parseWith (decode c) image).map (fun code => (code.foldl exec s).regs)

theorem runBytes_emit (c : Config) (s : State) :
    runBytes c (emit c) s = some (((lower c).foldl exec s).regs) := by
  unfold runBytes emit
  rw [parseWith_emit (decode c) Select.encode (lower c) (by rfl)]
  · rfl
  · rcases c with ⟨m, p⟩
    cases m <;> simp only [lower, Archi.eref, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] <;> intro i h
    all_goals repeat' first | (rcases h with rfl|h) | (subst i; rfl) | rfl

def value (rs : Regset) : Int32 :=
  if !(I32.eq (rs 3) I32.zero) then rs 4 else rs 5

theorem lower_correct (c : Config) (rs : Regset) (eq : Bool)
    (h : rs 3 = I32.zero ∨ rs 3 = I32.one) :
    ((lower c).foldl exec ⟨rs,eq⟩).regs 3 = value rs := by
  unfold lower
  have hm : I32.neg I32.one = I32.mone := rfl
  have hn : I32.eq I32.one I32.zero = false := rfl
  have hz (n : Int32) : I32.or I32.zero n = n := by rw [I32.or_commut, I32.or_zero]
  have he (x : Int32) : I32.sub (0#32) x = I32.neg x := I32.sub_zero_r x
  change rs 3#5 = I32.zero ∨ rs 3#5 = I32.one at h
  split <;> rcases h with h|h <;>
    simp [List.foldl, exec, Asm.exec, evalX, Asm.set, value] <;>
    rw [h] <;>
    simp only [he, hm, hn, I32.neg_zero, I32.eq_true, I32.and_mone, I32.and_zero,
      I32.not_zero, I32.not_mone, I32.or_zero, hz, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]

def sig : Signature := ⟨[.Xbool, .Xint, .Xint], .Xint, cc_default⟩

theorem abi (c : Config) :
    loc_arguments c sig = [.One (.R .R3), .One (.R .R4), .One (.R .R5)] ∧
    loc_result sig = .One .R3 := ⟨rfl,rfl⟩

def compile (c : Config) (f : Cminor.Function) : Option (List Byte) :=
  if f.fn_sig = sig ∧ f.fn_vars = [] ∧ f.fn_stackspace = 0 then
    match f.fn_params, f.fn_body with
    | [a,b,d], .Sifthenelse (.Evar x) (.Sreturn (some (.Evar y))) (.Sreturn (some (.Evar z))) =>
      if x = a ∧ y = b ∧ z = d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d then some (emit c) else none
    | _, _ => none
  else none

theorem compile_correct [ExternalCalls] (c : Config) (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (image : List Byte) (hc : compile c f = some image)
    (rs : Regset) (eq : Bool) (hbool : rs 3 = I32.zero ∨ rs 3 = I32.one) :
    ∃ rs', runBytes c image ⟨rs,eq⟩ = some rs' ∧
      ∃ m', Cminor.EvalFuncall ge m (.Internal f)
        [.Vint (rs 3), .Vint (rs 4), .Vint (rs 5)] E0 m' (.Vint (rs' 3)) := by
  unfold compile at hc
  split at hc
  next hs =>
    split at hc
    next a b d x y z hparams hbody =>
      split at hc
      next h =>
        cases hc
        obtain ⟨rfl, rfl, rfl, hxy, hxz, hyz⟩ := h
        let args := [Val.Vint (rs 3), Val.Vint (rs 4), Val.Vint (rs 5)]
        let e := Cminor.set_params args [x,y,z]
        obtain ⟨m₁, block, hm⟩ : ∃ mem b, Mem.alloc m 0 f.fn_stackspace = (mem,b) :=
          ⟨(Mem.alloc m 0 f.fn_stackspace).1, (Mem.alloc m 0 f.fn_stackspace).2, rfl⟩
        obtain ⟨m₂, hf⟩ := Mem.range_perm_free m₁ block 0 f.fn_stackspace (by
          rw [hs.2.2]; intro ofs ho; omega)
        have ht : Val.has_argtype_list args f.fn_sig.sig_args := by
          rw [hs.1]
          exact .cons hbool (.cons (by trivial) (.cons (by trivial) .nil))
        refine ⟨_, runBytes_emit .., m₂, ?_⟩
        rw [lower_correct c rs eq hbool]
        refine .eval_funcall_internal m f args m₁ block e E0 e m₁
          (.Out_return (some (.Vint (value rs)))) _ m₂ ht hm ?_ ?_ rfl hf
        · rw [hs.2.1, hparams]; rfl
        · rw [hbody]
          refine .exec_Sifthenelse _ _ _ _ _ _ _ (.Vint (rs 3)) _ _ _ _ _ (.eval_Evar ?_)
            (.bool_of_val_int _) ?_
          · simp only [e, args, Cminor.set_params, PTree.gss]
          · unfold value
            split
            · apply Cminor.ExecStmt.exec_Sreturn_some
              apply Cminor.EvalExpr.eval_Evar
              simp only [e, args, Cminor.set_params]
              rw [PTree.gso _ _ _ _ (Ne.symm hxy), PTree.gss]
            · apply Cminor.ExecStmt.exec_Sreturn_some
              apply Cminor.EvalExpr.eval_Evar
              simp only [e, args, Cminor.set_params]
              rw [PTree.gso _ _ _ _ (Ne.symm hxz), PTree.gso _ _ _ _ (Ne.symm hyz), PTree.gss]
      next => contradiction
    next => contradiction
  next => contradiction

end LCC.PowerPC.Select
