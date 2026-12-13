/-
  Decoding and source simulation for two-argument EABI long functions.
  No constraints on the upper half of incoming argument registers.
-/
import LCC.PowerPC.Long
import LCC.PowerPC.Leafproof

namespace LCC.PowerPC.Long

open Asm Encoding

private def decodeFields {α : Type} (n : Int32)
    (k : Nat → GPR → GPR → Int16 → Option α) : Option α :=
  let (op, tail) := fields 6 26 n
  let (x, tail) := fields 5 21 tail
  let (y, imm) := fields 5 16 tail
  k op.toNat x y imm

def Native.decode (n : Int32) : Option Native.Instruction :=
  decodeFields n fun op x y imm =>
    match op with
    | 30 =>
      match imm.toNat with
      | 0x000e => some (.insertHigh y x)
      | 0x0022 => some (.extractHigh y x)
      | _ => none
    | 31 =>
      let (z,xo) := fields 5 11 imm
      match xo.toNat with
      | 0x214 => some (.binary .add x y z)
      | 0x010 => some (.binary .sub x z y)
      | 0x1d2 => some (.binary .mul x y z)
      | 0x039 => some (.binary .and y x z)
      | 0x378 => some (.binary .or y x z)
      | 0x278 => some (.binary .xor y x z)
      | _ => none
    | _ => none

def Split.decode (n : Int32) : Option Split.Instruction :=
  decodeFields n fun op x y imm =>
    if op = 31 then
      let (z,xo) := fields 5 11 imm
      match xo.toNat with
      | 0x014 => some (.Paddc x y z)
      | 0x114 => some (.Padde x y z)
      | 0x010 => some (.Psubfc x y z)
      | 0x110 => some (.Psubfe x y z)
      | _ => match decodeX x y z xo with
        | some (.X k d a b) => some (.X k d a b)
        | _ => none
    else none

private def parseWith {α : Type} (decoder : Int32 → Option α) : List Byte → Option (List α)
  | a :: b :: c :: d :: rest =>
    let n := (a ++ b) ++ (c ++ d)
    match decoder n with
    | some i => (parseWith decoder rest).map (i :: ·)
    | none => if n = blr ∧ rest = [] then some [] else none
  | _ => none

private theorem parseWith_word {α : Type} (decoder : Int32 → Option α) (n : Int32)
    (i : α) (rest : List Byte) (h : decoder n = some i) :
    parseWith decoder (bytes n ++ rest) = (parseWith decoder rest).map (i :: ·) := by
  simp only [bytes, List.cons_append, List.nil_append, parseWith, fields_join, h]

private theorem parseWith_emit {α : Type} (decoder : Int32 → Option α) (encoder : α → Int32)
    (code : List α) (ret : decoder blr = none)
    (ok : ∀ i ∈ code, decoder (encoder i) = some i) :
    parseWith decoder ((code.map encoder ++ [blr]).flatMap bytes) = some code := by
  induction code with
  | nil =>
    change parseWith decoder [0x4e,0x80,0,0x20] = some []
    rw [parseWith]
    change (match decoder blr with
      | some i => (parseWith decoder []).map (i :: ·)
      | none => if blr = blr ∧ ([] : List Byte) = [] then some [] else none) = some []
    rw [ret]
    rfl
  | cons i code ih =>
    rw [List.map_cons, List.cons_append, List.flatMap_cons, parseWith_word _ _ _ _
      (ok i List.mem_cons_self), ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))]
    rfl

def runBytes (c : Config) (image : List Byte) (rs : Native.Regs) (ca : Int32) : Option Regset :=
  if Archi.splitlong c then
    (parseWith Split.decode image).map fun body => Split.run body (Native.words rs) ca
  else
    (parseWith Native.decode image).map fun body => Native.words (Native.run body rs)

theorem runBytes_emit (c : Config) (op : Op) (rs : Native.Regs) (ca : Int32) :
    runBytes c (emit c op) rs ca = some (Long.run c op rs ca) := by
  unfold runBytes emit code Long.run
  split
  · rw [parseWith_emit Split.decode Split.encode _ rfl]
    · rfl
    · cases op <;> simp only [Split.lower, List.mem_cons, List.not_mem_nil, or_false] <;>
        intro i h <;> repeat' first | (rcases h with rfl|h) | (subst i; rfl) | rfl
  · rw [parseWith_emit Native.decode Native.encode _ rfl]
    · rfl
    · cases op <;> simp only [Native.lower, List.mem_cons, List.not_mem_nil, or_false] <;>
        intro i h <;> rcases h with rfl|rfl|rfl|rfl <;> rfl

/-- Accept a closed register-only leaf returning a binary operation on
    two distinct long parameters in source order. -/
def compile (c : Config) (f : Cminor.Function) : Option (List Byte) :=
  if f.fn_sig = sig ∧ f.fn_vars = [] ∧ f.fn_stackspace = 0 then
    match f.fn_params, Leaf.returnExpr f.fn_body with
    | [a,b], some (.Ebinop src (.Evar x) (.Evar y)) =>
      if x = a ∧ y = b ∧ a ≠ b then (select src).map (emit c) else none
    | _, _ => none
  else none

theorem compile_correct [ExternalCalls] (c : Config) (ge : Cminor.genv) (m : Mem)
    (f : Cminor.Function) (image : List Byte) (h : compile c f = some image)
    (rs : Native.Regs) (ca : Int32) :
    let w := Native.words rs
    ∃ rs', runBytes c image rs ca = some rs' ∧
      ∃ m', Cminor.EvalFuncall ge m (.Internal f)
        [.Vlong (pair w 3 4), .Vlong (pair w 5 6)] E0 m' (.Vlong (pair rs' 3 4)) := by
  unfold compile at h
  split at h
  next hs =>
    split at h
    next a b src x y hargs hbody =>
      split at h
      next hxy =>
        obtain ⟨rfl, rfl, hne⟩ := hxy
        obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.mp h
        let w := Native.words rs
        let args := [Val.Vlong (pair w 3 4), Val.Vlong (pair w 5 6)]
        let e := Cminor.set_params args [x,y]
        obtain ⟨m₁, block, hm⟩ : ∃ mem b, Mem.alloc m 0 f.fn_stackspace = (mem,b) :=
          ⟨(Mem.alloc m 0 f.fn_stackspace).1, (Mem.alloc m 0 f.fn_stackspace).2, rfl⟩
        obtain ⟨m₂, hf⟩ := Mem.range_perm_free m₁ block 0 f.fn_stackspace (by
          rw [hs.2.2]; intro ofs ho; omega)
        have ht : Val.has_argtype_list args f.fn_sig.sig_args := by
          rw [hs.1]
          exact .cons (by trivial) (.cons (by trivial) .nil)
        refine ⟨Long.run c op rs ca, runBytes_emit .., m₂,
          .eval_funcall_internal m f args m₁ block e E0 e m₁
            (.Out_return (some (.Vlong (pair (Long.run c op rs ca) 3 4)))) _ m₂ ht hm ?_ ?_ rfl hf⟩
        · rw [hs.2.1, hargs]; rfl
        · apply Leaf.returnExpr_correct _ hbody
          exact .eval_Ebinop (.eval_Evar (by simp only [w, e, args, Cminor.set_params, PTree.gss]))
            (.eval_Evar (by
              simp only [e, args, Cminor.set_params]
              rw [PTree.gso _ _ _ _ (Ne.symm hne), PTree.gss]))
            (select_correct c m₁ rs ca src op hop)
      next => contradiction
    next => contradiction
  next => contradiction

end LCC.PowerPC.Long
