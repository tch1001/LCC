/- Execution plans for register-producing instruction sequences. -/
import LCC.AArch64.AsmMemory

namespace LCC.AArch64.Asmgen
open Asm Asm.Instruction Smallstep

/-- Non-empty, straight-line execution that may use X16 and the destination
    as scratch space. The destination is a Mach register. -/
inductive Writes (rel : Relocation) (ge : Asm.Genv)
    (dst : Preg) (v : Val) (k : Code) : Code → Regset → Prop where
  | last {i rs} (plain : ∀ l, i ≠ .Plabel l)
      (exec : ∀ f m, exec_instr rel ge f i rs m = .Next (write rs dst v) m) :
      Writes rel ge dst v k (i :: k) rs
  | literal {i rs} (plain : ∀ l, i ≠ .Plabel l)
      (exec : ∀ f m, exec_instr rel ge f i rs m =
        .Next (write (Asm.set rs (.IR .X16) .Vundef) dst v) m) :
      Writes rel ge dst v k (i :: k) rs
  | first {i c rs p x} (scratch : p = dst ∨ p = .IR .X16) (plain : ∀ l, i ≠ .Plabel l)
      (exec : ∀ f m, exec_instr rel ge f i rs m = .Next (write rs p x) m)
      (tail : Writes rel ge dst v k c (write rs p x)) :
      Writes rel ge dst v k (i :: c) rs
  | moves {c t rs rs' x} (run : Executes exec_move c rs t rs')
      (eff : Effect rs .X16 x rs') (tail : Writes rel ge dst v k t rs') :
      Writes rel ge dst v k c rs

theorem Writes.steps [ExternalCalls] (abi : Archi.AbiKind) (m : Mem)
    {rel : Relocation} {ge : Asm.Genv} {dst : Mreg} {v : Val} {k c : Code} {rs : Regset}
    (plan : Writes rel ge (preg_of dst) v k c rs) (loc : Located ge rs c) :
    ∃ t, Plus (Step abi rel) ge (.State rs m) E0 (.State t m) ∧ Located ge t k ∧
      t .SP = rs .SP ∧ SameBlock rs t ∧ t (preg_of dst) = v ∧
      ∀ r, r ≠ dst → t (preg_of r) = rs (preg_of r) := by
  have hd := preg_not_reserved dst
  induction plan with
  | @last i rs _ exec =>
    let u := write rs (preg_of dst) v
    have pc : u .PC = Val.offset_ptr (rs .PC) POfs.one := by
      simp [u, write, nextinstr, Asm.set, Ne.symm hd.2.2.2.2]
    refine ⟨u, plus_one _ (loc.step abi (fun f => exec f m)), loc.next pc, ?_,
      same_block_next pc, ?_, ?_⟩
    · simp [u, write, nextinstr, Asm.set, Ne.symm hd.2.2.2.1]
    · simp [u, write, nextinstr, Asm.set, hd.2.2.2.2]
    · intro r h
      have diff : preg_of r ≠ preg_of dst := fun e => h (preg_of_injective e)
      simp [u, write, nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, diff]
  | @literal i rs _ exec =>
    let u := write (Asm.set rs (.IR .X16) .Vundef) (preg_of dst) v
    have pc : u .PC = Val.offset_ptr (rs .PC) POfs.one := by
      simp [u, write, nextinstr, Asm.set, Ne.symm hd.2.2.2.2]
    refine ⟨u, plus_one _ (loc.step abi (fun f => exec f m)), loc.next pc, ?_,
      same_block_next pc, ?_, ?_⟩
    · simp [u, write, nextinstr, Asm.set, Ne.symm hd.2.2.2.1]
    · simp [u, write, nextinstr, Asm.set, hd.2.2.2.2]
    · intro r h
      have diff : preg_of r ≠ preg_of dst := fun e => h (preg_of_injective e)
      simp [u, write, nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, diff,
        (preg_not_reserved r).1]
  | @first i c rs p x scratch _ exec _ ih =>
    let u := write rs p x
    have pc : u .PC = Val.offset_ptr (rs .PC) POfs.one := by
      rcases scratch with rfl | rfl <;> simp [u, write, nextinstr, Asm.set, Ne.symm hd.2.2.2.2]
    have sp : u .SP = rs .SP := by
      rcases scratch with rfl | rfl <;> simp [u, write, nextinstr, Asm.set, Ne.symm hd.2.2.2.1]
    obtain ⟨t, tail, done, tsp, same, result, kept⟩ := ih (loc.next pc)
    refine ⟨t, plus_trans _ (plus_one _ (loc.step abi (fun f => exec f m))) tail rfl, done,
      tsp.trans sp, fun b h => same b (same_block_next pc b h), result, ?_⟩
    intro r h
    have diff : preg_of r ≠ p := by
      rcases scratch with rfl | rfl
      · exact fun e => h (preg_of_injective e)
      · exact (preg_not_reserved r).1
    rw [kept r h]
    simp [write, nextinstr, Asm.set, (preg_not_reserved r).2.2.2.2, diff]
  | moves run eff _ ih =>
    obtain ⟨steps, next⟩ := run.steps abi rel m loc
    obtain ⟨t, tail, done, tsp, same, result, kept⟩ := ih next
    exact ⟨t, star_plus_trans _ steps tail rfl, done,
      tsp.trans (eff.preserved _ (by decide) (by decide)),
      fun b h => same b (run.same_block b h), result, fun r h =>
        (kept r h).trans (eff.preserved _ (preg_not_reserved r).2.2.2.2 (preg_not_reserved r).1)⟩

section Arithmetic

variable (rel : Relocation) (ge : Asm.Genv) (rd : Ireg) (k : Code) (rs : Regset)

/-- Split an immediate into a 12-bit low and a shifted high part.
    Both add and subtract implement the same composition law. -/
private theorem aux_plan (src : Iregsp) (n : Int)
    (ins : Iregsp → Iregsp → Int → Instruction) (op : Val → Int → Val)
    (compose : ∀ x hi lo, op (op x hi) lo = op x (hi + lo))
    (plain : ∀ r a l, ins rd r a ≠ .Plabel l)
    (execute : ∀ f r a t m, exec_instr rel ge f (ins rd r a) t m =
      .Next (write t (.IR rd) (op (t (preg_of_iregsp r)) a)) m) :
    Writes rel ge (.IR rd) (op (rs (preg_of_iregsp src)) n) k (addimm_aux ins rd src n k) rs := by
  simp only [addimm_aux]
  split
  next h =>
    have he : n % 4096 = n := by omega
    rw [he]
    exact .last (plain _ _) (fun f m => execute f _ _ _ m)
  next =>
    split
    next h =>
      rw [h, Int.sub_zero]
      exact .last (plain _ _) (fun f m => execute f _ _ _ m)
    next =>
      refine .first (p := .IR rd) (.inl rfl) (plain _ _)
        (fun f m => execute f _ _ _ m) (.last (plain _ _) ?_)
      intro f m
      rw [execute]
      simp [preg_of_iregsp, write, nextinstr, Asm.set, compose]

private theorem plus32 (x : Val) (a b : Int) :
    Val.add (Val.add x (.Vint (I32.repr a))) (.Vint (I32.repr b)) =
      Val.add x (.Vint (I32.repr (a + b))) := by
  rw [Val.add_assoc]
  simp only [I32.repr, BitVec.ofInt_add]
  rfl

private theorem plus64 (x : Val) (a b : Int) :
    Val.addl (Val.addl x (.Vlong (I64.repr a))) (.Vlong (I64.repr b)) =
      Val.addl x (.Vlong (I64.repr (a + b))) := by
  rw [Val.addl_assoc]
  simp only [I64.repr, BitVec.ofInt_add]
  rfl

private theorem minus32 (x : Val) (a b : Int) :
    Val.sub (Val.sub x (.Vint (I32.repr a))) (.Vint (I32.repr b)) =
      Val.sub x (.Vint (I32.repr (a + b))) := by
  simp only [Val.sub_add_opp, I32.neg_repr, plus32, Int.neg_add]

private theorem minus64 (x : Val) (a b : Int) :
    Val.subl (Val.subl x (.Vlong (I64.repr a))) (.Vlong (I64.repr b)) =
      Val.subl x (.Vlong (I64.repr (a + b))) := by
  simp only [Val.subl_addl_opp, I64.neg_repr, plus64, Int.neg_add]

theorem addimm32_plan (src : Ireg) (n : Int32) (safe : src ≠ .X16) :
    Writes rel ge (.IR rd) (Val.add (rs (.IR src)) (.Vint n)) k (addimm32 rd src n k) rs := by
  simp only [addimm32]
  split
  · have h := aux_plan rel ge rd k rs src (I32.unsigned n) (Paddimm .W)
      (fun x a => Val.add x (.Vint (I32.repr a))) plus32 (by simp) (by intros; rfl)
    rwa [I32.repr_unsigned] at h
  split
  · have h := aux_plan rel ge rd k rs src (I32.unsigned (I32.neg n)) (Psubimm .W)
      (fun x a => Val.sub x (.Vint (I32.repr a))) minus32 (by simp) (by intros; rfl)
    rwa [I32.repr_unsigned, Val.sub_opp_add] at h
  split
  · obtain ⟨t, run, eff⟩ := loadimm32_correct .X16 (I32.neg n)
      (.Psub .W rd src .X16 .SOnone :: k) rs
    refine .moves run eff (.last (by simp) ?_)
    intro f m
    change Outcome.Next (write t (.IR rd) (Val.sub (t (.IR src)) (t (.IR .X16)))) m = _
    rw [eff.preserved _ (by simp) (by simp [safe]), eff.result, Val.sub_opp_add]
  · obtain ⟨t, run, eff⟩ := loadimm32_correct .X16 n (.Padd .W rd src .X16 .SOnone :: k) rs
    refine .moves run eff (.last (by simp) ?_)
    intro f m
    change Outcome.Next (write t (.IR rd) (Val.add (t (.IR src)) (t (.IR .X16)))) m = _
    rw [eff.preserved _ (by simp) (by simp [safe]), eff.result]

private theorem extend_zero (n : Int64) :
    Asm.eval_extend (.Vlong n) (.EOuxtx I32.zero) = .Vlong n := by
  change Val.Vlong (I64.shl' n I32.zero) = _
  rw [I64.shl'_zero]

theorem addimm64_plan (src : Iregsp) (n : Int64) (safe : preg_of_iregsp src ≠ .IR .X16) :
    Writes rel ge (.IR rd) (Val.addl (rs (preg_of_iregsp src)) (.Vlong n)) k
      (addimm64 rd src n k) rs := by
  have hpc : preg_of_iregsp src ≠ .PC := by cases src <;> simp [preg_of_iregsp]
  simp only [addimm64]
  split
  · have h := aux_plan rel ge rd k rs src (I64.unsigned n) (Paddimm .X)
      (fun x a => Val.addl x (.Vlong (I64.repr a))) plus64 (by simp) (by intros; rfl)
    rwa [I64.repr_unsigned] at h
  split
  · have h := aux_plan rel ge rd k rs src (I64.unsigned (I64.neg n)) (Psubimm .X)
      (fun x a => Val.subl x (.Vlong (I64.repr a))) minus64 (by simp) (by intros; rfl)
    rwa [I64.repr_unsigned, Val.subl_opp_addl] at h
  split
  · obtain ⟨t, run, eff⟩ := loadimm64_correct .X16 (I64.neg n)
      (.Psubext rd src .X16 (.EOuxtx I32.zero) :: k) rs
    refine .moves run eff (.last (by simp) ?_)
    intro f m
    change Outcome.Next (write t (.IR rd) (Val.subl (t (preg_of_iregsp src))
      (Asm.eval_extend (t (.IR .X16)) (.EOuxtx I32.zero)))) m = _
    rw [eff.preserved _ hpc safe, eff.result, extend_zero, Val.subl_opp_addl]
  · obtain ⟨t, run, eff⟩ := loadimm64_correct .X16 n
      (.Paddext rd src .X16 (.EOuxtx I32.zero) :: k) rs
    refine .moves run eff (.last (by simp) ?_)
    intro f m
    change Outcome.Next (write t (.IR rd) (Val.addl (t (preg_of_iregsp src))
      (Asm.eval_extend (t (.IR .X16)) (.EOuxtx I32.zero)))) m = _
    rw [eff.preserved _ hpc safe, eff.result, extend_zero]

theorem loadsymbol_plan (reloc : Ident → Bool) (id : Ident) (ofs : Ptrofs) (safe : rd ≠ .X16) :
    Writes rel ge (.IR rd) (LCC.Genv.symbol_address ge id ofs) k (loadsymbol reloc rd id ofs k) rs := by
  unfold loadsymbol
  split
  · split
    next h =>
      subst ofs
      exact .last (by simp) (fun _ _ => rfl)
    next =>
      let v := LCC.Genv.symbol_address ge id POfs.zero
      refine .first (p := .IR rd) (x := v) (.inl rfl) (by simp) (fun _ _ => rfl) ?_
      have h := addimm64_plan rel ge rd k (write rs (.IR rd) v) rd (POfs.to_int64 ofs)
        (by simp [preg_of_iregsp, safe])
      simp only [preg_of_iregsp, (write_effect rs rd v).result] at h
      unfold v at h
      rw [← LCC.Genv.shift_symbol_address_64 _ _ _ _ rfl, POfs.of_int64_eq,
        POfs.to_int64_eq, show POfs.add POfs.zero ofs = ofs from I64.add_zero_l ofs] at h
      simpa [POfs.to_int64_eq] using h
  · refine .first (p := .IR rd) (x := rel.high ge id ofs) (.inl rfl) (by simp)
      (fun _ _ => rfl) (.last (by simp) ?_)
    intro f m
    let t := write rs (.IR rd) (rel.high ge id ofs)
    change Outcome.Next (write t (.IR rd) (Val.addl (t (.IR rd)) (rel.low ge id ofs))) m = _
    have read : t (.IR rd) = rel.high ge id ofs := (write_effect _ _ _).result
    rw [read, rel.high_low]

end Arithmetic

end LCC.AArch64.Asmgen
