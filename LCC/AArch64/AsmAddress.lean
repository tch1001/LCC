/-
  Correctness of the address computation preceding an AArch64 load or
  store. X16 is reserved, so the prefix may overwrite it freely.
-/
import LCC.AArch64.AsmStack
import LCC.AArch64.EvalProof

namespace LCC.AArch64.Asmgen
open Asm Asm.Instruction Smallstep

inductive AddressPlan (rel : Relocation) (ge : Asm.Genv)
    (ins : Asm.Addressing → Instruction) (k : Code) (v : Val) : Code → Regset → Prop where
  | direct {a rs} (addr : Val.lessdef v (Asm.eval_addressing rel ge a rs)) :
      AddressPlan rel ge ins k v (ins a :: k) rs
  | scratch {i c rs x} (plain : ∀ l, i ≠ .Plabel l)
      (run : ∀ f m, exec_instr rel ge f i rs m = .Next (write rs (.IR .X16) x) m)
      (tail : AddressPlan rel ge ins k v c (write rs (.IR .X16) x)) :
      AddressPlan rel ge ins k v (i :: c) rs
  | moves {c t rs rs' x} (run : Executes exec_move c rs t rs')
      (eff : Effect rs .X16 x rs') (tail : AddressPlan rel ge ins k v t rs') :
      AddressPlan rel ge ins k v c rs

theorem AddressPlan.weaken {rel : Relocation} {ge : Asm.Genv} {ins : Asm.Addressing → Instruction}
    {k c : Code} {v w : Val} {rs : Regset} (plan : AddressPlan rel ge ins k v c rs)
    (le : Val.lessdef w v) : AddressPlan rel ge ins k w c rs := by
  induction plan with
  | direct h => exact .direct (Val.lessdef_trans _ _ _ le h)
  | scratch p h _ ih => exact .scratch p h ih
  | moves h e _ ih => exact .moves h e ih

theorem AddressPlan.prepare [ExternalCalls] (abi : Archi.AbiKind) (m : Mem)
    {rel : Relocation} {ge : Asm.Genv} {ins : Asm.Addressing → Instruction}
    {k c : Code} {v : Val} {rs : Regset} (plan : AddressPlan rel ge ins k v c rs)
    (loc : Located ge rs c) :
    ∃ t a, Star (Step abi rel) ge (.State rs m) E0 (.State t m) ∧
      Located ge t (ins a :: k) ∧ SameBlock rs t ∧
      t .SP = rs .SP ∧ (∀ r, t (preg_of r) = rs (preg_of r)) ∧
      Val.lessdef v (Asm.eval_addressing rel ge a t) := by
  induction plan with
  | @direct a rs h =>
    exact ⟨rs, a, .refl _, loc, (fun _ h => h), rfl, (fun _ => rfl), h⟩
  | @scratch i c rs x _ run _ ih =>
    let u := write rs (.IR .X16) x
    obtain ⟨t, a, steps, next, same, tsp, kept, addr⟩ := ih (loc.next (rs' := u) rfl)
    refine ⟨t, a, .step (loc.step abi (fun f => run f m)) steps rfl, next,
      (fun b h => same b (same_block_next (rs := rs) rfl b h)), tsp, ?_, addr⟩
    intro r
    exact (kept r).trans ((write_effect rs .X16 x).preserved _
      (preg_not_reserved r).2.2.2.2 (preg_not_reserved r).1)
  | moves run eff _ ih =>
    obtain ⟨moves, loc'⟩ := run.steps abi rel m loc
    obtain ⟨t, a, steps, next, same, tsp, kept, addr⟩ := ih loc'
    refine ⟨t, a, star_trans _ moves steps rfl, next,
      (fun b h => same b (run.same_block b h)), tsp.trans (eff.preserved _ (by decide) (by decide)),
      ?_, addr⟩
    exact fun r => (kept r).trans (eff.preserved _
      (preg_not_reserved r).2.2.2.2 (preg_not_reserved r).1)

section Plans

variable (rel : Relocation) (ge : Asm.Genv) (ins : Asm.Addressing → Instruction) (k : Code)
    (rs : Regset)

theorem address_indexed (r : Iregsp) (ofs : Int64) (size : Int)
    (safe : preg_of_iregsp r ≠ .IR .X16) :
    AddressPlan rel ge ins k (Val.addl (rs (preg_of_iregsp r)) (.Vlong ofs))
      (indexed_memory_access ins size r ofs k) rs := by
  simp only [indexed_memory_access, POfs.to_int64_eq]
  split
  · exact .direct (.lessdef_refl _)
  · obtain ⟨t, run, eff⟩ := loadimm64_correct .X16 ofs (ins (.ADreg r .X16) :: k) rs
    refine .moves run eff (.direct ?_)
    have hpc : preg_of_iregsp r ≠ .PC := by cases r <;> simp [preg_of_iregsp]
    simp only [Asm.eval_addressing, eff.preserved _ hpc safe, eff.result]
    exact .lessdef_refl _

private theorem addl_zero (v w : Val) :
    Val.addl (Val.addl v w) (.Vlong I64.zero) = Val.addl v w := by
  have hz : I64.zero = 0 := rfl
  cases v <;> cases w <;> simp [Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq,
    POfs.add, I64.add, hz]

private theorem shift_zero (v : Val) : Val.lessdef (Val.shll v (.Vint I32.zero)) v := by
  cases v <;> try exact .lessdef_undef _
  simp only [Val.shll, if_pos (show I32.ltu I32.zero I64.iwordsize' = true by decide), I64.shl'_zero]
  exact .lessdef_refl _

private theorem address_shift_scratch (r t : Ireg) (n : Int32) :
    AddressPlan rel ge ins k (Val.addl (rs (.IR r)) (Val.shll (rs (.IR t)) (.Vint n)))
      (.Padd .X .X16 r t (.SOlsl n) :: ins (.ADimm (.RR1 .X16) I64.zero) :: k) rs := by
  let v := Val.addl (rs (.IR r)) (Val.shll (rs (.IR t)) (.Vint n))
  refine .scratch (x := v) (by simp) (fun _ _ => rfl) (.direct ?_)
  change Val.lessdef v (Val.addl v (.Vlong I64.zero))
  unfold v
  rw [addl_zero]
  exact .lessdef_refl _

private theorem address_ext_scratch (r t : Ireg) (ex : Extension) (n : Amount64)
    (safe : r ≠ .X16) :
    AddressPlan rel ge ins k (Val.addl (rs (.IR r)) (AArch64.eval_extend ex (rs (.IR t)) n))
      (arith_extended Paddext (Padd .X) .X16 r t ex n
        (ins (.ADimm (.RR1 .X16) I64.zero) :: k)) rs := by
  unfold arith_extended
  split
  · let v := Val.addl (rs (.IR r)) (AArch64.eval_extend ex (rs (.IR t)) n)
    refine .scratch (x := v) (by simp) (by intros; cases ex <;> rfl) (.direct ?_)
    change Val.lessdef v (Val.addl v (.Vlong I64.zero))
    unfold v
    rw [addl_zero]
    exact .lessdef_refl _
  · cases ex
    · refine .scratch (i := .Pcvtsw2x .X16 t) (x := Val.longofint (rs (.IR t)))
        (by simp) (fun _ _ => rfl) ?_
      have h := address_shift_scratch rel ge ins k
        (write rs (.IR .X16) (Val.longofint (rs (.IR t)))) r .X16 n
      simpa [write, nextinstr, Asm.set, safe, AArch64.eval_extend] using h
    · refine .scratch (i := .Pcvtuw2x .X16 t) (x := Val.longofintu (rs (.IR t)))
        (by simp) (fun _ _ => rfl) ?_
      have h := address_shift_scratch rel ge ins k
        (write rs (.IR .X16) (Val.longofintu (rs (.IR t)))) r .X16 n
      simpa [write, nextinstr, Asm.set, safe, AArch64.eval_extend] using h

private theorem address_global (id : Ident) (ofs : Ptrofs) (small : Bool) :
    AddressPlan rel ge ins k (LCC.Genv.symbol_address ge id ofs)
      (.Padrp .X16 id ofs :: (if small then ins (.ADadr (.RR1 .X16) id ofs) :: k
       else .Paddadr .X16 .X16 id ofs :: ins (.ADimm (.RR1 .X16) I64.zero) :: k)) rs := by
  refine .scratch (x := rel.high ge id ofs) (by simp) (fun _ _ => rfl) ?_
  cases small
  · let v := Val.addl (rel.high ge id ofs) (rel.low ge id ofs)
    refine .scratch (x := v) (by simp) (fun _ _ => rfl) (.direct ?_)
    change Val.lessdef _ (Val.addl v (.Vlong I64.zero))
    unfold v
    rw [addl_zero, rel.high_low]
    exact .lessdef_refl _
  · refine .direct ?_
    change Val.lessdef _ (Val.addl (rel.high ge id ofs) (rel.low ge id ofs))
    rw [rel.high_low]
    exact .lessdef_refl _

end Plans


def address_value (ge : Asm.Genv) (rs : Regset) (addr : AArch64.Addressing)
    (args : List Mreg) : Val :=
  (AArch64.eval_addressing ge (rs .SP) addr (Mach.reglist (rs ∘ preg_of) args)).getD .Vundef

private theorem safe_reg {a : Mreg} {r : Ireg} (hr : ireg_of a = .ok r) : r ≠ .X16 :=
  fun he => (preg_not_reserved a).1 ((ireg_of_eq hr).trans (congrArg Preg.IR he))

set_option maxHeartbeats 1200000 in
theorem address_plan (rel : Relocation) (ge : Asm.Genv) (rs : Regset)
    {syms : Symbols} {sz : Int} {addr : AArch64.Addressing} {args : List Mreg}
    {ins : Asm.Addressing → Instruction} {k ac : Code}
    (tr : transl_addressing syms sz addr args ins k = .ok ac) :
    AddressPlan rel ge ins k (address_value ge rs addr args) ac rs := by
  cases addr with
  | Aindexed n =>
    cases args with
    | nil => contradiction
    | cons a l =>
      cases l with
      | cons => contradiction
      | nil =>
        simp only [transl_addressing, Res.bind_def, Res.pure_def] at tr
        cases ha : ireg_of a <;> simp only [ha, Res.bind] at tr <;> try contradiction
        rename_i r
        change AddressPlan _ _ _ _ (Val.addl (rs (preg_of a)) (.Vlong n)) _ _
        rw [ireg_of_eq ha]
        have h := address_indexed rel ge ins k rs (.RR1 r) n sz (by
          simp [preg_of_iregsp, safe_reg ha])
        simp only [indexed_memory_access, POfs.to_int64_eq, preg_of_iregsp] at h
        split at tr <;> cases tr <;> simpa [*] using h
  | Aindexed2 =>
    cases args with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil => contradiction
      | cons b l =>
        cases l with
        | cons => contradiction
        | nil =>
          simp only [transl_addressing, Res.bind_def, Res.pure_def] at tr
          cases ha : ireg_of a <;> simp only [ha, Res.bind] at tr <;> try contradiction
          cases hb : ireg_of b <;> simp only [hb] at tr <;> try contradiction
          cases tr
          change AddressPlan _ _ _ _ (Val.addl (rs (preg_of a)) (rs (preg_of b))) _ _
          rw [ireg_of_eq ha, ireg_of_eq hb]
          exact .direct (.lessdef_refl _)
  | Aindexed2shift n =>
    cases args with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil => contradiction
      | cons b l =>
        cases l with
        | cons => contradiction
        | nil =>
          simp only [transl_addressing, Res.bind_def, Res.pure_def] at tr
          cases ha : ireg_of a <;> simp only [ha, Res.bind] at tr <;> try contradiction
          cases hb : ireg_of b <;> simp only [hb] at tr <;> try contradiction
          change AddressPlan _ _ _ _
            (Val.addl (rs (preg_of a)) (Val.shll (rs (preg_of b)) (.Vint n.val))) _ _
          rw [ireg_of_eq ha, ireg_of_eq hb]
          split at tr
          next h =>
            cases tr
            rw [h]
            exact .direct (Val.addl_lessdef _ _ _ _ (.lessdef_refl _) (shift_zero _))
          next =>
            split at tr <;> cases tr
            · exact .direct (.lessdef_refl _)
            · exact address_shift_scratch rel ge ins k rs _ _ _
  | Aindexed2ext ex n =>
    cases args with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil => contradiction
      | cons b l =>
        cases l with
        | cons => contradiction
        | nil =>
          simp only [transl_addressing, Res.bind_def, Res.pure_def] at tr
          cases ha : ireg_of a <;> simp only [ha, Res.bind] at tr <;> try contradiction
          cases hb : ireg_of b <;> simp only [hb] at tr <;> try contradiction
          change AddressPlan _ _ _ _
            (Val.addl (rs (preg_of a)) (AArch64.eval_extend ex (rs (preg_of b)) n)) _ _
          rw [ireg_of_eq ha, ireg_of_eq hb]
          split at tr <;> cases tr
          · cases ex <;> exact .direct (.lessdef_refl _)
          · exact address_ext_scratch rel ge ins k rs _ _ _ _ (safe_reg ha)
  | Aglobal id ofs =>
    cases args with
    | cons => contradiction
    | nil =>
      change AddressPlan _ _ _ _ (LCC.Genv.symbol_address ge id ofs) _ _
      simp only [transl_addressing, Res.pure_def] at tr
      split at tr
      · contradiction
      next h =>
        split at tr <;> cases tr
        · exact address_global rel ge ins k rs id ofs true
        · simp only [loadsymbol, if_neg h]
          exact address_global rel ge ins k rs id ofs false
  | Ainstack n =>
    cases args with
    | cons => contradiction
    | nil =>
      change Res.ok (indexed_memory_access ins sz .XSP n k) = .ok ac at tr
      cases tr
      refine (address_indexed rel ge ins k rs .XSP n sz (by decide)).weaken ?_
      change Val.lessdef (Val.offset_ptr (rs .SP) n) (Val.addl (rs .SP) (.Vlong n))
      cases rs .SP <;> try exact .lessdef_undef _
      simp only [Val.offset_ptr, Val.addl, LCC.Archi.ptr64, POfs.of_int64_eq, if_true]
      exact .lessdef_refl _

theorem address_lessdef {ge : Mach.genv} {tge : Asm.Genv}
    {rs : Regset} {ms : Mach.regset} {sp v : Val} {addr : AArch64.Addressing} {args : List Mreg}
    (sym : ∀ id, LCC.Genv.find_symbol tge id = LCC.Genv.find_symbol ge id)
    (agree : Agree ms rs) (hsp : rs .SP = sp)
    (eval : AArch64.eval_addressing ge sp addr (Mach.reglist ms args) = some v) :
    Val.lessdef v (address_value tge rs addr args) := by
  unfold address_value
  rw [eval_addressing_preserved ge tge sym, hsp]
  cases args with
  | nil =>
    cases addr <;> try contradiction
    all_goals cases eval; exact .lessdef_refl _
  | cons a l =>
    all_goals cases l with
    | nil =>
      cases addr <;> try contradiction
      cases eval
      exact Val.addl_lessdef _ _ _ _ (agree a) (.lessdef_refl _)
    | cons b l =>
      all_goals cases l with
      | cons => cases addr <;> contradiction
      | nil =>
        cases addr <;> try contradiction
        all_goals cases eval
        all_goals apply Val.addl_lessdef _ _ _ _ (agree a)
        · exact agree b
        · exact BinaryInt.Oshll.eval_lessdef (agree b) (.lessdef_refl _)
        · rename_i ex n
          have h : ∀ {x y : Val}, Val.lessdef x y →
              Val.lessdef (AArch64.eval_extend ex x n) (AArch64.eval_extend ex y n) := by
            intro x y h
            cases h
            · exact .lessdef_refl _
            · cases ex <;> exact .lessdef_undef _
          exact h (agree b)

end LCC.AArch64.Asmgen
