/-
  Translate the first matching Mach label to an assembly PC. This follows
  the code generator recursively, including variable-length constants.
-/
import LCC.AArch64.AsmCoverage

namespace LCC.AArch64.Asmgen
open Asm Smallstep

variable {calls : Bool}

theorem transl_table_inv {syms : Symbols} {f : Mach.Function} {p : Bool}
    {a : Mreg} {tbl : List Label} {k ac : Code}
    (h : transl_instr syms f (.Mjumptable a tbl) p k = .ok ac) :
    ∃ r, preg_of a = .IR r ∧ ac = .Pbtbl r tbl :: k := by
  change Res.bind (ireg_of a) (fun r => .ok (.Pbtbl r tbl :: k)) = .ok ac at h
  cases ha : ireg_of a <;> simp only [ha, Res.bind] at h
  · cases h
    exact ⟨_, ireg_of_eq ha, rfl⟩
  · contradiction

/-- The prefix of `c` before the suffix `k` passes label lookup on to
    `finish`. A matching label uses `some`; a suffix without any label
    requirement can use lookup in `k` itself. -/
def TargetLabel (lbl : Label) (c k : Code) (finish : Int → Option Int := some) : Prop :=
  ∃ pre, c = pre ++ k ∧ ∀ pos, label_pos lbl pos c = finish (pos + list_length_z pre)

theorem TargetLabel.here (lbl : Label) (k : Code) : TargetLabel lbl (.Plabel lbl :: k) k := by
  refine ⟨[.Plabel lbl], rfl, ?_⟩
  intro pos
  rw [label_pos, if_pos ((is_label_correct _ _).mpr rfl)]
  rfl

variable {finish : Int → Option Int}

theorem TargetLabel.skip {lbl : Label} {i : Instruction} {c k : Code}
    (h : TargetLabel lbl c k finish) (different : i ≠ .Plabel lbl) : TargetLabel lbl (i :: c) k finish := by
  obtain ⟨pre, rfl, pos⟩ := h
  refine ⟨i :: pre, rfl, ?_⟩
  intro n
  rw [label_pos, if_neg (fun e => different ((is_label_correct _ _).mp e)), pos]
  apply congrArg finish
  simp only [list_length_z, List.length_cons, Int.natCast_add, Int.natCast_one]
  omega

theorem TargetLabel.moves {lbl : Label} {c t k : Code} {rs rs' : Regset}
    (h : TargetLabel lbl t k finish) (run : Executes exec_move c rs t rs') : TargetLabel lbl c k finish := by
  induction run with
  | done => exact h
  | step step _ ih =>
    apply (ih h).skip
    rintro rfl
    contradiction

theorem Writes.labels {rel : Relocation} {ge : Asm.Genv} {r : Preg}
    {k ac : Code} {v : Val} {rs : Regset} {lbl : Label} {target : Code}
    (plan : Writes rel ge r v k ac rs) (h : TargetLabel lbl k target finish) : TargetLabel lbl ac target finish := by
  induction plan with
  | last p _ | literal p _ => exact h.skip (p _)
  | first _ p _ _ ih => exact ih.skip (p _)
  | moves run _ _ ih => exact ih.moves run

theorem CondPlan.labels {rel : Relocation} {ge : Asm.Genv} {m : Mem}
    {cc : Testcond} {v : Option Bool} {k ac : Code} {rs : Regset} {lbl : Label} {target : Code}
    (plan : CondPlan rel ge m cc v k ac rs) (h : TargetLabel lbl k target finish) : TargetLabel lbl ac target finish := by
  induction plan with
  | last p _ _ _ => exact h.skip (p _)
  | moves run _ _ ih => exact ih.moves run

theorem ChoicePlan.labels {rel : Relocation} {ge : Asm.Genv} {m : Mem}
    {r : Preg} {v : Val} {k ac : Code} {rs : Regset} {lbl : Label} {target : Code}
    (plan : ChoicePlan rel ge m r v k ac rs) (h : TargetLabel lbl k target finish) : TargetLabel lbl ac target finish := by
  cases plan with
  | plain p _ => exact p.labels h
  | tested plan p _ => exact plan.labels (h.skip (p _))

theorem SupportedOp.labels {op : Operation} {args : List Mreg} {dst : Mreg}
    {reloc : Ident → Bool} {lbl : Label} {c t k : Code} (ok : SupportedOp op args)
    (tr : transl_op reloc op args dst t = .ok c) (h : TargetLabel lbl t k finish) :
    TargetLabel lbl c k finish := by
  cases ok with
  | cmp _ _ =>
    exact (cmp_plan (.ofLow (fun _ _ _ => 0)) (LCC.Genv.empty_genv []) Mem.empty
      (fun _ => .Vundef) tr).labels h
  | sel _ _ _ _ _ =>
    exact (select_plan (.ofLow (fun _ _ _ => 0)) (LCC.Genv.empty_genv []) Mem.empty
      (fun _ => .Vundef) tr).labels h
  | rounded sz n r =>
    have plan := rounded_plan sz n (.ofLow (fun _ _ _ => 0)) (LCC.Genv.empty_genv [])
      (fun _ => .Vundef) tr
    exact plan.labels h
  | reg ok =>
    let rs : Regset := fun _ => .Vptr .xH 0
    have plan := ok.plan (.ofLow (fun _ _ _ => 0)) (LCC.Genv.empty_genv []) rs
      (b := .xH) (p := 0) rfl tr
    exact plan.labels h
  | int n =>
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm32 rd n t)) = .ok c at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    obtain ⟨_, run, _⟩ := loadimm32_correct _ n t (fun _ => .Vundef)
    exact h.moves run
  | long n =>
    change Res.bind (ireg_of dst) (fun rd => .ok (loadimm64 rd n t)) = .ok c at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases tr
    obtain ⟨_, run, _⟩ := loadimm64_correct _ n t (fun _ => .Vundef)
    exact h.moves run
  | bin b a1 a2 =>
    rw [b.transl] at tr
    simp only [Res.bind_def, Res.pure_def] at tr
    cases hd : ireg_of dst <;> simp only [hd, Res.bind] at tr <;> try contradiction
    cases h1 : ireg_of a1 <;> simp only [h1] at tr <;> try contradiction
    cases h2 : ireg_of a2 <;> simp only [h2] at tr <;> try contradiction
    cases tr
    exact h.skip (by cases b <;> intro hbad <;> cases hbad)

def Resolved (calls : Bool) (syms : Symbols) (f : Mach.Function) (lbl : Label) (ac : Code) (c : Mach.code) : Prop :=
  SupportedCode calls c ∧ ∃ k, transl_code syms f c false = .ok k ∧ TargetLabel lbl ac k

theorem Resolved.skip {syms : Symbols} {f : Mach.Function} {lbl : Label}
    {ac : Code} {c : Mach.code} {i : Instruction} (h : Resolved calls syms f lbl ac c)
    (diff : i ≠ .Plabel lbl) : Resolved calls syms f lbl (i :: ac) c := by
  obtain ⟨good, k, tr, target⟩ := h
  exact ⟨good, k, tr, target.skip diff⟩

theorem TargetLabel.access {lbl : Label}
    {ac k : Code} {ins : Asm.Addressing → Instruction}
    {load : Bool} {r : Preg} {chunk : MemoryChunk} (h : TargetLabel lbl ac k finish)
    (a : Access load r chunk ins) (sz : Int) (base : Iregsp) (ofs : Ptrofs) :
    TargetLabel lbl (indexed_memory_access ins sz base ofs ac) k finish := by
  unfold indexed_memory_access
  dsimp only
  split
  · exact h.skip (a.no_label _ _)
  · obtain ⟨_, run, _⟩ := loadimm64_correct .X16 (POfs.to_int64 ofs)
      (ins (.ADreg base .X16) :: ac) (fun _ => .Vundef)
    exact (h.skip (a.no_label _ _)).moves run

theorem TargetLabel.epilogue {f : Mach.Function} {lbl : Label}
    {ac k : Code} (h : TargetLabel lbl ac k finish) :
    TargetLabel lbl (make_epilogue f ac) k finish := by
  have a : Access true (.IR .X30) .Mint64 (Instruction.Pldrx .X30) :=
    ⟨by simp, by intros; rfl⟩
  exact (h.skip (i := .Pfreeframe f.fn_stacksize f.fn_link_ofs) (by simp)).access a 8 .XSP _

theorem AddressPlan.labels {rel : Relocation} {ge : Asm.Genv}
    {ins : Asm.Addressing → Instruction} {k ac : Code} {v : Val} {rs : Regset}
    {lbl : Label} {target : Code} (plan : AddressPlan rel ge ins k v ac rs)
    (plain : ∀ a l, ins a ≠ .Plabel l) (h : TargetLabel lbl k target finish) :
    TargetLabel lbl ac target finish := by
  induction plan with
  | direct => exact h.skip (plain _ _)
  | scratch p _ _ ih => exact ih.skip (p _)
  | moves run _ _ ih => exact ih.moves run

theorem TargetLabel.memory {syms : Symbols} {lbl : Label}
    {ac k target : Code} {ins : Asm.Addressing → Instruction}
    {load : Bool} {r : Preg} {chunk : MemoryChunk}
    {sz : Int} {addr : AArch64.Addressing} {args : List Mreg}
    (h : TargetLabel lbl k target finish)
    (tr : transl_addressing syms sz addr args ins k = .ok ac) (a : Access load r chunk ins) :
    TargetLabel lbl ac target finish := by
  -- Label placement is independent of register contents and symbol values.
  have plan := address_plan (.ofLow (fun _ _ _ => 0)) (LCC.Genv.empty_genv []) (fun _ => .Vundef) tr
  exact plan.labels a.no_label h

/-- Translating an instruction preserves continuation lookup except
    when the instruction itself defines the label. -/
theorem TargetLabel.instr {syms : Symbols} {f : Mach.Function} {lbl : Label}
    {i : Mach.Instruction} {k ac rest : Code} {p : Bool} (target : TargetLabel lbl k rest finish)
    (hi : transl_instr syms f i p k = .ok ac) (diff : i ≠ .Mlabel lbl) :
    TargetLabel lbl ac rest finish := by
  cases i with
  | Mreturn =>
    change Res.ok (make_epilogue f (.Pret .X30 :: k)) = .ok ac at hi
    cases hi
    exact (target.skip (i := .Pret .X30) (by simp)).epilogue
  | Mtailcall =>
    obtain ⟨i, rfl, plain, _⟩ := transl_tailcall_inv hi
    exact (target.skip (plain _)).epilogue
  | Mop op args dst =>
    change transl_op syms.relocatable op args dst k = .ok ac at hi
    exact (SupportedOp.of_translation hi).labels hi target
  | Mgetstack ofs ty dst =>
    change loadind .XSP ofs ty dst k = .ok ac at hi
    obtain ⟨ins, size, rfl, a⟩ := loadind_inv hi
    exact target.access a size .XSP ofs
  | Mgetparam ofs ty dst =>
    obtain ⟨arg, ha, rfl⟩ := transl_getparam_inv hi
    obtain ⟨ins, size, rfl, a⟩ := loadind_inv ha
    have h := target.access a size (.RR1 .X15) ofs
    split
    · exact h
    · have load : Access true (.IR .X15) .Mint64 (Instruction.Pldrx .X15) :=
        ⟨by simp, by intros; rfl⟩
      exact h.access load 8 .XSP _
  | Msetstack src ofs ty =>
    change storeind src .XSP ofs ty k = .ok ac at hi
    obtain ⟨ins, size, rfl, a⟩ := storeind_inv hi
    exact target.access a size .XSP ofs
  | Mload chunk addr args dst =>
    change transl_load syms chunk addr args dst k = .ok ac at hi
    obtain ⟨ins, size, haddr, a⟩ := transl_load_inv hi
    exact target.memory haddr a
  | Mstore chunk addr args src =>
    change transl_store syms chunk addr args src k = .ok ac at hi
    obtain ⟨ins, size, haddr, a⟩ := transl_store_inv hi
    exact target.memory haddr a
  | Mcall =>
    obtain ⟨i, rfl, plain, _⟩ := transl_call_inv hi
    exact target.skip (plain _)
  | Mbuiltin ef args res =>
    change Res.ok (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k) =
      .ok ac at hi
    cases hi
    exact target.skip (by simp)
  | Mlabel l =>
    change Res.ok (.Plabel l :: k) = .ok ac at hi
    cases hi
    have hl : l ≠ lbl := fun e => diff (congrArg Mach.Instruction.Mlabel e)
    exact target.skip (by simp [hl])
  | Mgoto l =>
    change Res.ok (.Pb l :: k) = .ok ac at hi
    cases hi
    exact target.skip (by simp)
  | Mcond cond args l =>
    change transl_cond_branch cond args l k = .ok ac at hi
    have plan := branch_plan (.ofLow (fun _ _ _ => 0)) (LCC.Genv.empty_genv [])
      Mem.empty (fun _ => .Vundef) hi
    cases plan with
    | direct plain _ => exact target.skip (plain _)
    | tested flags => exact flags.labels (target.skip (by simp))
  | Mjumptable =>
    obtain ⟨r, _, rfl⟩ := transl_table_inv hi
    exact target.skip (by simp)

theorem SupportedCode.resolve {syms : Symbols} {f : Mach.Function} {lbl : Label}
    {ac : Code} {p : Bool} {c c' : Mach.code} (body : SupportedCode calls c)
    (tr : transl_code syms f c p = .ok ac) (find : Mach.find_label lbl c = some c') :
    Resolved calls syms f lbl ac c' := by
  induction c generalizing ac p with
  | nil => contradiction
  | cons i c ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    have tail : SupportedCode calls c := by cases body <;> assumption
    rw [Mach.find_label] at find
    have test := Mach.is_label_correct lbl i
    split at find
    · rename_i h
      rw [if_pos h] at test
      subst i
      change Res.ok (.Plabel lbl :: k) = .ok ac at hi
      cases hi
      cases find
      exact ⟨tail, k, hk, .here _ _⟩
    · rename_i h
      rw [if_neg h] at test
      obtain ⟨good, suffix, ht, target⟩ := ih tail hk find
      exact ⟨good, suffix, ht, target.instr hi test⟩

theorem resolve_function {syms : Symbols} {f : Mach.Function} {tf : Asm.Function}
    {lbl : Label} {c : Mach.code} (body : SupportedCode calls f.fn_code)
    (tr : transf_function syms f = .ok tf) (find : Mach.find_label lbl f.fn_code = some c) :
    Resolved calls syms f lbl tf.fn_code c := by
  obtain ⟨ac, ht, _, shape, _⟩ := transf_function_inv tr
  rw [shape]
  exact ((body.resolve ht find).skip (by simp)).skip (by simp)

end LCC.AArch64.Asmgen
