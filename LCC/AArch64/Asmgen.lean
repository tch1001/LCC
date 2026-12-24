/- CompCert aarch64/Asmgen.v. Lower Mach instructions, functions and programs. -/
import LCC.AArch64.AsmgenOp
import LCC.AArch64.Mach

namespace LCC.AArch64.Asmgen
open Asm Asm.Instruction

/-- The two upstream symbol-placement queries are explicit compiler inputs. -/
structure Symbols where
  relocatable : Ident → Bool
  aligned : Ident → Int → Bool
  /-- The alignment of a variable, for the linker of `Machine/Loader.lean`. -/
  alignment : Ident → Nat := fun _ => 16

def transl_cond_branch_default (c : Condition) (args : List Mreg) (lbl : Label) (k : Code) :=
  transl_cond c args (Pbc (cond_for_cond c) lbl :: k)

def transl_cond_branch (c : Condition) (args : List Mreg) (lbl : Label) (k : Code) : Res Code := do
  let fallback := fun _ : Unit => transl_cond_branch_default c args lbl k
  let testbit := fun (a : Mreg) (bit : Option Int32)
      (ins : Ireg → Int32 → Label → Instruction) =>
    match bit with
    | some n => do return ins (← ireg_of a) n lbl :: k
    | none => fallback ()
  match args, c with
  | [a], .Ccompimm .Cne n | [a], .Ccompuimm .Cne n =>
      if n = I32.zero then return Pcbnz .W (← ireg_of a) lbl :: k
      fallback ()
  | [a], .Ccompimm .Ceq n | [a], .Ccompuimm .Ceq n =>
      if n = I32.zero then return Pcbz .W (← ireg_of a) lbl :: k
      fallback ()
  | [a], .Ccomplimm .Cne n | [a], .Ccompluimm .Cne n =>
      if n = I64.zero then return Pcbnz .X (← ireg_of a) lbl :: k
      fallback ()
  | [a], .Ccomplimm .Ceq n | [a], .Ccompluimm .Ceq n =>
      if n = I64.zero then return Pcbz .X (← ireg_of a) lbl :: k
      fallback ()
  | [a], .Cmaskzero n => testbit a (I32.is_power2 n) (Ptbz .W)
  | [a], .Cmasknotzero n => testbit a (I32.is_power2 n) (Ptbnz .W)
  | [a], .Cmasklzero n => testbit a (I64.is_power2' n) (Ptbz .X)
  | [a], .Cmasklnotzero n => testbit a (I64.is_power2' n) (Ptbnz .X)
  | _, _ => fallback ()

def offset_representable (sz : Int) (ofs : Int64) : Bool :=
  let size := I64.repr sz
  ofs == I64.sign_ext 9 ofs ||
    (I64.modu ofs size == I64.zero && I64.ltu ofs (I64.shl size (I64.repr 12)))

def indexed_memory_access (ins : Asm.Addressing → Instruction)
    (sz : Int) (base : Iregsp) (ofs : Ptrofs) (k : Code) :=
  let n := POfs.to_int64 ofs
  if offset_representable sz n then ins (.ADimm base n) :: k
  else loadimm64 .X16 n (ins (.ADreg base .X16) :: k)

def transl_addressing (syms : Symbols) (sz : Int) (addr : AArch64.Addressing)
    (args : List Mreg) (ins : Asm.Addressing → Instruction) (k : Code) : Res Code := do
  match addr, args with
  | .Aindexed ofs, [a] =>
      let r ← ireg_of a
      if offset_representable sz ofs then return ins (.ADimm r ofs) :: k
      return loadimm64 .X16 ofs (ins (.ADreg r .X16) :: k)
  | .Aindexed2, [a,b] => return ins (.ADreg (← ireg_of a) (← ireg_of b)) :: k
  | .Aindexed2shift n, [a,b] =>
      let r ← ireg_of a
      let t ← ireg_of b
      if n.val = I32.zero then return ins (.ADreg r t) :: k
      if I32.shl I32.one n = I32.repr sz then return ins (.ADlsl r t n) :: k
      return Padd .X .X16 r t (.SOlsl n) :: ins (.ADimm (.RR1 .X16) I64.zero) :: k
  | .Aindexed2ext x n, [a,b] =>
      let r ← ireg_of a
      let t ← ireg_of b
      if n.val = I32.zero ∨ I32.shl I32.one n = I32.repr sz then
        return ins (match x with | .Xsgn32 => .ADsxt r t n | .Xuns32 => .ADuxt r t n) :: k
      return arith_extended Paddext (Padd .X) .X16 r t x n
        (ins (.ADimm (.RR1 .X16) I64.zero) :: k)
  | .Aglobal id ofs, [] =>
      if syms.relocatable id then Res.assertionFailed
      else if I64.modu ofs (POfs.repr sz) == POfs.zero && syms.aligned id sz then
        return Padrp .X16 id ofs :: ins (.ADadr (.RR1 .X16) id ofs) :: k
      else return loadsymbol syms.relocatable .X16 id ofs (ins (.ADimm (.RR1 .X16) I64.zero) :: k)
  | .Ainstack ofs, [] => return indexed_memory_access ins sz .XSP ofs k
  | _, _ => .error (msg "Asmgen.transl_addressing")

def transl_load (syms : Symbols) (chunk : MemoryChunk) (addr : AArch64.Addressing)
    (args : List Mreg) (dst : Mreg) (k : Code) : Res Code := do
  let emit := fun size ins => transl_addressing syms size addr args ins k
  match chunk with
  | .Mint8unsigned => emit 1 (Pldrb .W (← ireg_of dst))
  | .Mint8signed => emit 1 (Pldrsb .W (← ireg_of dst))
  | .Mint16unsigned => emit 2 (Pldrh .W (← ireg_of dst))
  | .Mint16signed => emit 2 (Pldrsh .W (← ireg_of dst))
  | .Mint32 => emit 4 (Pldrw (← ireg_of dst))
  | .Mint64 => emit 8 (Pldrx (← ireg_of dst))
  | .Mfloat32 => emit 4 (Pldrs (← freg_of dst))
  | .Mfloat64 => emit 8 (Pldrd (← freg_of dst))
  | .Many32 => emit 4 (Pldrw_a (← ireg_of dst))
  | .Many64 => emit 8 (Pldrx_a (← ireg_of dst))
  | _ => .error (msg "Asmgen.transl_load")

def transl_store (syms : Symbols) (chunk : MemoryChunk) (addr : AArch64.Addressing)
    (args : List Mreg) (src : Mreg) (k : Code) : Res Code := do
  let emit := fun size ins => transl_addressing syms size addr args ins k
  match chunk with
  | .Mint8unsigned => emit 1 (Pstrb (← ireg_of src))
  | .Mint16unsigned => emit 2 (Pstrh (← ireg_of src))
  | .Mint32 => emit 4 (Pstrw (← ireg_of src))
  | .Mint64 => emit 8 (Pstrx (← ireg_of src))
  | .Mfloat32 => emit 4 (Pstrs (← freg_of src))
  | .Mfloat64 => emit 8 (Pstrd (← freg_of src))
  | .Many32 => emit 4 (Pstrw_a (← ireg_of src))
  | .Many64 => emit 8 (Pstrx_a (← ireg_of src))
  | _ => .error (msg "Asmgen.transl_store")

def loadind (base : Iregsp) (ofs : Ptrofs) (ty : Typ) (dst : Mreg) (k : Code) : Res Code :=
  let emit := fun ins size => Res.ok (indexed_memory_access ins size base ofs k)
  match ty, preg_of dst with
  | .Tint, .IR rd => emit (Pldrw rd) 4
  | .Tlong, .IR rd => emit (Pldrx rd) 8
  | .Tsingle, .FR rd => emit (Pldrs rd) 4
  | .Tfloat, .FR rd => emit (Pldrd rd) 8
  | .Tany32, .IR rd => emit (Pldrw_a rd) 4
  | .Tany64, .IR rd => emit (Pldrx_a rd) 8
  | .Tany64, .FR rd => emit (Pldrd_a rd) 8
  | _, _ => .error (msg "Asmgen.loadind")

def storeind (src : Mreg) (base : Iregsp) (ofs : Ptrofs) (ty : Typ) (k : Code) : Res Code :=
  let emit := fun ins size => Res.ok (indexed_memory_access ins size base ofs k)
  match ty, preg_of src with
  | .Tint, .IR rd => emit (Pstrw rd) 4
  | .Tlong, .IR rd => emit (Pstrx rd) 8
  | .Tsingle, .FR rd => emit (Pstrs rd) 4
  | .Tfloat, .FR rd => emit (Pstrd rd) 8
  | .Tany32, .IR rd => emit (Pstrw_a rd) 4
  | .Tany64, .IR rd => emit (Pstrx_a rd) 8
  | .Tany64, .FR rd => emit (Pstrd_a rd) 8
  | _, _ => .error (msg "Asmgen.storeind")

def loadptr (base : Iregsp) (ofs : Ptrofs) (dst : Ireg) (k : Code) :=
  indexed_memory_access (Pldrx dst) 8 base ofs k

def storeptr (src : Ireg) (base : Iregsp) (ofs : Ptrofs) (k : Code) :=
  indexed_memory_access (Pstrx src) 8 base ofs k

def make_epilogue (f : Mach.Function) (k : Code) :=
  loadptr .XSP f.fn_retaddr_ofs .X30 (Pfreeframe f.fn_stacksize f.fn_link_ofs :: k)

def transl_instr (syms : Symbols) (f : Mach.Function) (i : Mach.Instruction)
    (parent : Bool) (k : Code) : Res Code := do
  match i with
  | .Mgetstack ofs ty dst => loadind .XSP ofs ty dst k
  | .Msetstack src ofs ty => storeind src .XSP ofs ty k
  | .Mgetparam ofs ty dst =>
      let c ← loadind (.RR1 .X15) ofs ty dst k
      return if parent then c else loadptr .XSP f.fn_link_ofs .X15 c
  | .Mop op args res => transl_op syms.relocatable op args res k
  | .Mload chunk addr args dst => transl_load syms chunk addr args dst k
  | .Mstore chunk addr args src => transl_store syms chunk addr args src k
  | .Mcall sig (.inl r) => return Pblr (← ireg_of r) sig :: k
  | .Mcall sig (.inr id) => return Pbl id sig :: k
  | .Mtailcall sig (.inl r) => return make_epilogue f (Pbr (← ireg_of r) sig :: k)
  | .Mtailcall sig (.inr id) => return make_epilogue f (Pbs id sig :: k)
  | .Mbuiltin ef args res =>
      return Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k
  | .Mlabel lbl => return Plabel lbl :: k
  | .Mgoto lbl => return Pb lbl :: k
  | .Mcond cond args lbl => transl_cond_branch cond args lbl k
  | .Mjumptable arg table => return Pbtbl (← ireg_of arg) table :: k
  | .Mreturn => return make_epilogue f (Pret .X30 :: k)

def it1_is_parent (before : Bool) : Mach.Instruction → Bool
  | .Msetstack .. => before
  | .Mgetparam _ _ dst => dst != .R15
  | .Mop _ _ res => before && res != .R15
  | _ => false

def transl_code (syms : Symbols) (f : Mach.Function) : Mach.code → Bool → Res Code
  | [], _ => .ok []
  | i :: il, parent => do
      let c ← transl_code syms f il (it1_is_parent parent i)
      transl_instr syms f i parent c

def transl_code_rec (syms : Symbols) (f : Mach.Function) :
    Mach.code → Bool → (Code → Res Code) → Res Code
  | [], _, k => k []
  | i :: il, parent, k =>
      transl_code_rec syms f il (it1_is_parent parent i)
        (fun c => (transl_instr syms f i parent c) >>= k)

def transl_code' (syms : Symbols) (f : Mach.Function) (il : Mach.code) (parent : Bool) :=
  transl_code_rec syms f il parent .ok

def transl_function (syms : Symbols) (f : Mach.Function) : Res Asm.Function := do
  let c ← transl_code' syms f f.fn_code true
  return ⟨f.fn_sig, Pallocframe f.fn_stacksize f.fn_link_ofs f.fn_retaddr_ofs ::
    Pcfi_rel_offset (POfs.to_int f.fn_retaddr_ofs) :: c⟩

def transf_function (syms : Symbols) (f : Mach.Function) : Res Asm.Function := do
  let tf ← transl_function syms f
  if POfs.max_unsigned < list_length_z tf.fn_code then .error (msg "code size exceeded")
  else return tf

def transf_fundef (syms : Symbols) := transf_partial_fundef (transf_function syms)

def transf_program (syms : Symbols) (p : Mach.program) : Res Asm.Program :=
  transform_partial_program (transf_fundef syms) p

theorem transl_code_rec_correct (syms : Symbols) (f : Mach.Function)
    (il : Mach.code) (parent : Bool) (k : Code → Res Code) :
    transl_code_rec syms f il parent k = (transl_code syms f il parent >>= k) := by
  induction il generalizing parent k with
  | nil => rfl
  | cons i il ih =>
      simp only [transl_code_rec, transl_code, ih, bind_assoc]

theorem transl_code'_correct (syms : Symbols) (f : Mach.Function)
    (il : Mach.code) (parent : Bool) :
    transl_code' syms f il parent = transl_code syms f il parent := by
  unfold transl_code'
  rw [transl_code_rec_correct]
  cases transl_code syms f il parent <;> rfl

theorem transf_function_inv {syms : Symbols} {f : Mach.Function} {tf : Asm.Function}
    (h : transf_function syms f = .ok tf) :
    ∃ c, transl_code syms f f.fn_code true = .ok c ∧ tf.fn_sig = f.fn_sig ∧
      tf.fn_code = Pallocframe f.fn_stacksize f.fn_link_ofs f.fn_retaddr_ofs ::
        Pcfi_rel_offset (POfs.to_int f.fn_retaddr_ofs) :: c ∧
      list_length_z tf.fn_code ≤ POfs.max_unsigned := by
  simp only [transf_function, transl_function, transl_code'_correct, Res.bind_def, Res.pure_def] at h
  cases hc : transl_code syms f f.fn_code true <;> simp only [hc, Res.bind] at h
  · split at h
    · contradiction
    · cases h
      exact ⟨_, rfl, rfl, rfl, Int.le_of_not_gt (by assumption)⟩
  · contradiction

end LCC.AArch64.Asmgen
