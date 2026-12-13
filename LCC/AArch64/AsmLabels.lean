/-
  Translate the first matching Mach label to an assembly PC. This follows
  the code generator recursively, including variable-length constants.
-/
import LCC.AArch64.AsmParam
import LCC.AArch64.AsmSelect

namespace LCC.AArch64.Asmgen
open Asm Smallstep

inductive SupportedOp : Operation → List Mreg → Prop where
  | cmp (c : Condition) (args : List Mreg) : SupportedOp (.Ocmp c) args
  | sel (c : Condition) (ty : Typ) (a b : Mreg) (args : List Mreg) :
      SupportedOp (.Osel c ty) (a :: b :: args)
  | rounded (sz : Isize) (n : Int32) (r : Mreg) : SupportedOp (rounded_op sz n) [r]
  | reg {op args} (ok : RegisterOp op args) : SupportedOp op args
  | int (x : Int32) : SupportedOp (.Ointconst x) []
  | long (x : Int64) : SupportedOp (.Olongconst x) []
  | bin (b : BinaryInt) (a1 a2 : Mreg) : SupportedOp b.op [a1, a2]

/-- Signed and unsigned zero tests for either integer width. -/
structure ZeroTest where
  size : Isize
  unsigned : Bool
  eq : Bool

def ZeroTest.cond (z : ZeroTest) : Condition :=
  let cmp := if z.eq then Comparison.Ceq else .Cne
  match z.size, z.unsigned with
  | .W, false => .Ccompimm cmp I32.zero
  | .W, true => .Ccompuimm cmp I32.zero
  | .X, false => .Ccomplimm cmp I64.zero
  | .X, true => .Ccompluimm cmp I64.zero

def ZeroTest.instr (z : ZeroTest) (r : Ireg) (lbl : Label) : Instruction :=
  if z.eq then .Pcbz z.size r lbl else .Pcbnz z.size r lbl

theorem ZeroTest.transl (z : ZeroTest) (a : Mreg) (lbl : Label) (k : Code) :
    transl_cond_branch z.cond [a] lbl k = (do return z.instr (← ireg_of a) lbl :: k) := by
  rcases z with ⟨sz, u, e⟩
  cases sz <;> cases u <;> cases e <;> rfl

theorem ZeroTest.ireg {z : ZeroTest} {a : Mreg} {lbl : Label} {k c : Code}
    (h : transl_cond_branch z.cond [a] lbl k = .ok c) :
    ∃ r, preg_of a = .IR r ∧ c = z.instr r lbl :: k := by
  rw [z.transl] at h
  cases ha : ireg_of a <;> simp only [ha, Res.bind_def, Res.pure_def, Res.bind] at h
  · cases h
    exact ⟨_, ireg_of_eq ha, rfl⟩
  · contradiction

/-- This predicate only inspects instruction syntax. -/
inductive SupportedCode (calls : Bool) : Mach.code → Prop where
  | nil : SupportedCode calls []
  | returning {c} (tail : SupportedCode calls c) : SupportedCode calls (.Mreturn :: c)
  | op {op args dst c} (ok : SupportedOp op args) (tail : SupportedCode calls c) :
      SupportedCode calls (.Mop op args dst :: c)
  | get {ofs ty dst c} (tail : SupportedCode calls c) : SupportedCode calls (.Mgetstack ofs ty dst :: c)
  | param {ofs ty dst c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mgetparam ofs ty dst :: c)
  | put {src ofs ty c} (tail : SupportedCode calls c) : SupportedCode calls (.Msetstack src ofs ty :: c)
  | load {chunk addr args dst c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mload chunk addr args dst :: c)
  | store {chunk addr args src c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mstore chunk addr args src :: c)
  | builtin {ef args res c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mbuiltin ef args res :: c)
  | label {lbl c} (tail : SupportedCode calls c) : SupportedCode calls (.Mlabel lbl :: c)
  | jump {lbl c} (tail : SupportedCode calls c) : SupportedCode calls (.Mgoto lbl :: c)
  | cond (z : ZeroTest) {a lbl c} (tail : SupportedCode calls c) :
      SupportedCode calls (.Mcond z.cond [a] lbl :: c)
  | table {a tbl c} (tail : SupportedCode calls c) : SupportedCode calls (.Mjumptable a tbl :: c)

  | tailcall {sg ros c} (enabled : calls = true) (tail : SupportedCode calls c) :
      SupportedCode calls (.Mtailcall sg ros :: c)
  | call {sg ros c} (enabled : calls = true) (tail : SupportedCode calls c) :
      SupportedCode calls (.Mcall sg ros :: c)

theorem SupportedCode.ret {calls : Bool} : SupportedCode calls [.Mreturn] := .returning .nil

abbrev IntegerCode := SupportedCode false

variable {calls : Bool}

theorem transl_cons_inv {syms : Symbols} {f : Mach.Function} {p : Bool}
    {i : Mach.Instruction} {c : Mach.code} {ac : Code}
    (tr : transl_code syms f (i :: c) p = .ok ac) :
    ∃ k, transl_code syms f c (it1_is_parent p i) = .ok k ∧
      transl_instr syms f i p k = .ok ac := by
  simp only [transl_code, Res.bind_def] at tr
  cases ht : transl_code syms f c (it1_is_parent p i) <;>
    simp only [ht, Res.bind] at tr <;> try contradiction
  exact ⟨_, rfl, tr⟩

theorem transl_table_inv {syms : Symbols} {f : Mach.Function} {p : Bool}
    {a : Mreg} {tbl : List Label} {k ac : Code}
    (h : transl_instr syms f (.Mjumptable a tbl) p k = .ok ac) :
    ∃ r, preg_of a = .IR r ∧ ac = .Pbtbl r tbl :: k := by
  change Res.bind (ireg_of a) (fun r => .ok (.Pbtbl r tbl :: k)) = .ok ac at h
  cases ha : ireg_of a <;> simp only [ha, Res.bind] at h
  · cases h
    exact ⟨_, ireg_of_eq ha, rfl⟩
  · contradiction

def TargetLabel (lbl : Label) (c k : Code) : Prop :=
  ∃ pre, c = pre ++ k ∧ ∀ pos, label_pos lbl pos c = some (pos + list_length_z pre)

theorem TargetLabel.here (lbl : Label) (k : Code) : TargetLabel lbl (.Plabel lbl :: k) k := by
  refine ⟨[.Plabel lbl], rfl, ?_⟩
  intro pos
  rw [label_pos, if_pos ((is_label_correct _ _).mpr rfl)]
  rfl

theorem TargetLabel.skip {lbl : Label} {i : Instruction} {c k : Code}
    (h : TargetLabel lbl c k) (different : i ≠ .Plabel lbl) : TargetLabel lbl (i :: c) k := by
  obtain ⟨pre, rfl, pos⟩ := h
  refine ⟨i :: pre, rfl, ?_⟩
  intro n
  rw [label_pos, if_neg (fun e => different ((is_label_correct _ _).mp e)), pos]
  simp only [list_length_z, List.length_cons, Int.natCast_add, Int.natCast_one, Option.some.injEq]
  omega

theorem TargetLabel.moves {lbl : Label} {c t k : Code} {rs rs' : Regset}
    (h : TargetLabel lbl t k) (run : Executes exec_move c rs t rs') : TargetLabel lbl c k := by
  induction run with
  | done => exact h
  | step step _ ih =>
    apply (ih h).skip
    rintro rfl
    contradiction

theorem Writes.labels {rel : Relocation} {ge : Asm.Genv} {r : Preg}
    {k ac : Code} {v : Val} {rs : Regset} {lbl : Label} {target : Code}
    (plan : Writes rel ge r v k ac rs) (h : TargetLabel lbl k target) : TargetLabel lbl ac target := by
  induction plan with
  | last p _ | literal p _ => exact h.skip (p _)
  | first _ p _ _ ih => exact ih.skip (p _)
  | moves run _ _ ih => exact ih.moves run

theorem CondPlan.labels {rel : Relocation} {ge : Asm.Genv} {m : Mem}
    {cc : Testcond} {v : Option Bool} {k ac : Code} {rs : Regset} {lbl : Label} {target : Code}
    (plan : CondPlan rel ge m cc v k ac rs) (h : TargetLabel lbl k target) : TargetLabel lbl ac target := by
  induction plan with
  | last p _ _ _ => exact h.skip (p _)
  | moves run _ _ ih => exact ih.moves run

theorem ChoicePlan.labels {rel : Relocation} {ge : Asm.Genv} {m : Mem}
    {r : Preg} {v : Val} {k ac : Code} {rs : Regset} {lbl : Label} {target : Code}
    (plan : ChoicePlan rel ge m r v k ac rs) (h : TargetLabel lbl k target) : TargetLabel lbl ac target := by
  cases plan with
  | plain p _ => exact p.labels h
  | tested plan p _ => exact plan.labels (h.skip (p _))

theorem SupportedOp.labels {op : Operation} {args : List Mreg} {dst : Mreg}
    {reloc : Ident → Bool} {lbl : Label} {c t k : Code} (ok : SupportedOp op args)
    (tr : transl_op reloc op args dst t = .ok c) (h : TargetLabel lbl t k) :
    TargetLabel lbl c k := by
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

theorem Resolved.access {syms : Symbols} {f : Mach.Function} {lbl : Label}
    {ac : Code} {c : Mach.code} {ins : Asm.Addressing → Instruction}
    {load : Bool} {r : Preg} {chunk : MemoryChunk} (h : Resolved calls syms f lbl ac c)
    (a : Access load r chunk ins) (sz : Int) (base : Iregsp) (ofs : Ptrofs) :
    Resolved calls syms f lbl (indexed_memory_access ins sz base ofs ac) c := by
  unfold indexed_memory_access
  dsimp only
  split
  · exact h.skip (a.no_label _ _)
  · obtain ⟨good, k, tr, target⟩ := h
    obtain ⟨_, run, _⟩ := loadimm64_correct .X16 (POfs.to_int64 ofs)
      (ins (.ADreg base .X16) :: ac) (fun _ => .Vundef)
    exact ⟨good, k, tr, (target.skip (a.no_label _ _)).moves run⟩

theorem Resolved.epilogue {syms : Symbols} {f : Mach.Function} {lbl : Label}
    {ac : Code} {c : Mach.code} (h : Resolved calls syms f lbl ac c) :
    Resolved calls syms f lbl (make_epilogue f ac) c := by
  have a : Access true (.IR .X30) .Mint64 (Instruction.Pldrx .X30) :=
    ⟨by simp, by intros; rfl⟩
  exact (h.skip (i := .Pfreeframe f.fn_stacksize f.fn_link_ofs) (by simp)).access a 8 .XSP _

theorem AddressPlan.labels {rel : Relocation} {ge : Asm.Genv}
    {ins : Asm.Addressing → Instruction} {k ac : Code} {v : Val} {rs : Regset}
    {lbl : Label} {target : Code} (plan : AddressPlan rel ge ins k v ac rs)
    (plain : ∀ a l, ins a ≠ .Plabel l) (h : TargetLabel lbl k target) :
    TargetLabel lbl ac target := by
  induction plan with
  | direct => exact h.skip (plain _ _)
  | scratch p _ _ ih => exact ih.skip (p _)
  | moves run _ _ ih => exact ih.moves run

theorem Resolved.memory {syms : Symbols} {f : Mach.Function} {lbl : Label}
    {ac k : Code} {c : Mach.code} {ins : Asm.Addressing → Instruction}
    {load : Bool} {r : Preg} {chunk : MemoryChunk}
    {sz : Int} {addr : AArch64.Addressing} {args : List Mreg}
    (h : Resolved calls syms f lbl k c)
    (tr : transl_addressing syms sz addr args ins k = .ok ac) (a : Access load r chunk ins) :
    Resolved calls syms f lbl ac c := by
  obtain ⟨good, body, code, target⟩ := h
  -- Label placement is independent of register contents and symbol values.
  have plan := address_plan (.ofLow (fun _ _ _ => 0)) (LCC.Genv.empty_genv []) (fun _ => .Vundef) tr
  exact ⟨good, body, code, plan.labels a.no_label target⟩

theorem SupportedCode.resolve {syms : Symbols} {f : Mach.Function} {lbl : Label}
    {ac : Code} {p : Bool} {c c' : Mach.code} (body : SupportedCode calls c)
    (tr : transl_code syms f c p = .ok ac) (find : Mach.find_label lbl c = some c') :
    Resolved calls syms f lbl ac c' := by
  induction body generalizing ac p with
  | nil => contradiction
  | returning _ ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change Res.ok (make_epilogue f (.Pret .X30 :: k)) = .ok ac at hi
    cases hi
    exact ((ih hk find).skip (i := .Pret .X30) (by simp)).epilogue
  | tailcall _ _ ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    obtain ⟨i, rfl, plain, _⟩ := transl_tailcall_inv hi
    exact ((ih hk find).skip (plain _)).epilogue
  | op ok _ ih =>
    obtain ⟨t, ht, hop⟩ := transl_op_inv tr
    obtain ⟨good, k, hk, target⟩ := ih ht find
    exact ⟨good, k, hk, ok.labels hop target⟩
  | @get ofs ty dst c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change loadind .XSP ofs ty dst k = .ok ac at hi
    obtain ⟨ins, size, rfl, a⟩ := loadind_inv hi
    exact (ih hk find).access a size .XSP ofs
  | @param ofs ty dst c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    obtain ⟨arg, ha, rfl⟩ := transl_getparam_inv hi
    obtain ⟨ins, size, rfl, a⟩ := loadind_inv ha
    have h := (ih hk find).access a size (.RR1 .X15) ofs
    split
    · exact h
    · have load : Access true (.IR .X15) .Mint64 (Instruction.Pldrx .X15) :=
        ⟨by simp, by intros; rfl⟩
      exact h.access load 8 .XSP _
  | @put src ofs ty c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change storeind src .XSP ofs ty k = .ok ac at hi
    obtain ⟨ins, size, rfl, a⟩ := storeind_inv hi
    exact (ih hk find).access a size .XSP ofs
  | @load chunk addr args dst c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change transl_load syms chunk addr args dst k = .ok ac at hi
    obtain ⟨ins, size, haddr, a⟩ := transl_load_inv hi
    exact (ih hk find).memory haddr a
  | @store chunk addr args src c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change transl_store syms chunk addr args src k = .ok ac at hi
    obtain ⟨ins, size, haddr, a⟩ := transl_store_inv hi
    exact (ih hk find).memory haddr a
  | call _ _ ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    obtain ⟨i, rfl, plain, _⟩ := transl_call_inv hi
    exact (ih hk find).skip (plain _)
  | @builtin ef args res c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change Res.ok (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: k) =
      .ok ac at hi
    cases hi
    exact (ih hk find).skip (by simp)
  | @label l c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change Res.ok (.Plabel l :: k) = .ok ac at hi
    cases hi
    by_cases h : lbl = l
    · subst l
      simp only [Mach.find_label, Mach.is_label, decide_true, if_true, Option.some.injEq] at find
      subst c'
      exact ⟨tail, k, hk, .here _ _⟩
    · simp only [Mach.find_label, Mach.is_label, h, decide_false, Bool.false_eq_true, if_false] at find
      exact (ih hk find).skip (by simp [Ne.symm h])
  | @jump l c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change Res.ok (.Pb l :: k) = .ok ac at hi
    cases hi
    exact (ih hk find).skip (by simp)
  | @cond z a l c tail ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    change transl_cond_branch z.cond [a] l k = .ok ac at hi
    obtain ⟨r, _, rfl⟩ := ZeroTest.ireg hi
    exact (ih hk find).skip (by unfold ZeroTest.instr; split <;> simp)
  | table _ ih =>
    obtain ⟨k, hk, hi⟩ := transl_cons_inv tr
    obtain ⟨r, _, rfl⟩ := transl_table_inv hi
    exact (ih hk find).skip (by simp)

theorem resolve_function {syms : Symbols} {f : Mach.Function} {tf : Asm.Function}
    {lbl : Label} {c : Mach.code} (body : SupportedCode calls f.fn_code)
    (tr : transf_function syms f = .ok tf) (find : Mach.find_label lbl f.fn_code = some c) :
    Resolved calls syms f lbl tf.fn_code c := by
  obtain ⟨ac, ht, _, shape, _⟩ := transf_function_inv tr
  rw [shape]
  exact ((body.resolve ht find).skip (by simp)).skip (by simp)

end LCC.AArch64.Asmgen
