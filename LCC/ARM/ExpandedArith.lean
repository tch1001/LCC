/- Arithmetic builtins in expanded code. -/
import LCC.ARM.ExpandedFrame

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg Ireg Asmgen Instruction ShiftOp

/-! ## Words and carries -/

theorem carry_add (a b c d : Int32) :
    I64.add (I64.ofwords a b) (I64.ofwords c d) =
      I64.ofwords (I32.add (I32.add a c) (I32.add_carry b d I32.zero)) (I32.add b d) := I64.decompose_add ..

/-- `subCarry` with the carry of a comparison. -/
theorem carry_sub (a b c d : Int32) :
    I64.sub (I64.ofwords a b) (I64.ofwords c d) =
      I64.ofwords (I32.sub (I32.sub a c) (I32.sub I32.one (if I32.cmpu .Cge b d then I32.one else I32.zero)))
        (I32.sub b d) := by
  rw [I64.decompose_sub]
  congr 2
  have cmp : I32.cmpu .Cge b d = !decide (b.toNat < d.toNat) := rfl
  simp only [I32.sub_borrow,cmp,I32.unsigned,show I32.zero.toNat = 0 from rfl]
  by_cases h : b.toNat < d.toNat
  · rw [if_pos (by omega)]; simp [h]; rfl
  · rw [if_neg (by omega)]; simp [h]; rfl

theorem neg_sub (h l : Int32) : I64.neg (I64.ofwords h l) = I64.sub (I64.ofwords 0 0) (I64.ofwords h l) := by
  have : I64.ofwords 0 0 = 0 := by decide
  rw [this]
  exact (BitVec.zero_sub _).symm

/-- The meaning of the byte-order builtins does not depend on the byte order. -/
theorem reversed (cfg : Config) (n : Nat) (x : Int) :
    @Upper.decode_int ⟨cfg⟩ (@Upper.encode_int ⟨cfg⟩ n x).reverse = decode_int (encode_int n x).reverse := by
  unfold Upper.decode_int Upper.encode_int Upper.rev_if_be
  cases @Upper.Archi.big_endian ⟨cfg⟩
  · rfl
  · simp only [if_true,List.reverse_reverse]; rfl

theorem swap_words (n : Int64) :
    I64.repr (decode_int (encode_int 8 (I64.unsigned n)).reverse) =
      I64.ofwords (byteswap (I64.loword n)) (byteswap (I64.hiword n)) := by
  have rev : ∀ l : List Byte, rev_if_be l = l := fun _ => rfl
  have word : ∀ x : Int32, I32.unsigned (byteswap x) = int_of_bytes (bytes_of_int 4 (I32.unsigned x)).reverse := by
    intro x
    have r := int_of_bytes_range (bytes_of_int 4 (I32.unsigned x)).reverse
    rw [List.length_reverse,length_bytes_of_int] at r
    simp only [byteswap,decode_int,encode_int,rev]
    refine I32.unsigned_repr _ r.1 ?_
    have : (2:Int)^(4*8) = I32.max_unsigned + 1 := by decide
    omega
  rw [I64.ofwords_add,word,word]
  simp only [decode_int,encode_int,rev,bytes_of_int64,List.reverse_append,int_of_bytes_append,
    List.length_reverse,length_bytes_of_int]
  rw [show 4*8 = 32 from rfl,Int.add_comm]

/-! ## Registers of the source program -/

/-- A register that the code before expansion can name. -/
def Data (p : Preg) : Prop := p ≠ PC ∧ p ≠ IR SP ∧ p ≠ IR RA ∧ ∀ b, p ≠ CR b

def DataArg : Arg → Prop
  | .BA p => Data p
  | .BA_splitlong a b | .BA_addptr a b => DataArg a ∧ DataArg b
  | _ => True

def DataRes : Result → Prop
  | .BR p => Data p
  | .BR_none => True
  | .BR_splitlong a b => DataRes a ∧ DataRes b

theorem data_arg (a : BuiltinArg Mreg) : DataArg (map_builtin_arg preg_of a) := by
  induction a <;> simp_all [map_builtin_arg,DataArg]
  exact preg_of_data _

theorem data_res (a : BuiltinRes Mreg) : DataRes (map_builtin_res preg_of a) := by
  induction a <;> simp_all [map_builtin_res,DataRes]
  exact preg_of_data _

/-- The registers of the source program are at least as defined. -/
def Meets (x rs : Regset) : Prop :=
  ∀ q, if_preg q = true → q ≠ IR IR14 → Lessdef (x q) (rs q)

theorem Meets.trans {x y z : Regset} (h : Meets x y) (g : Meets y z) : Meets x z := by
  intro q ok ne
  rcases h q ok ne with e|e
  · exact .inl e
  · rw [e]; exact g q ok ne

theorem Meets.of_eq {x rs : Regset} (h : ∀ q, if_preg q = true → q ≠ IR IR14 → rs q = x q) : Meets x rs :=
  fun q ok ne => .inr (h q ok ne).symm

theorem Meets.agree {ms : Mach.regset} {sp : Val} {x rs : Regset} (h : Meets x rs) (ag : Agree ms sp x)
    (d : sp ≠ Vundef) : Agree ms sp rs := by
  constructor
  · rcases h (IR SP) rfl (by decide) with e|e
    · exact (d (ag.stack.symm.trans e)).elim
    · rw [← e]; exact ag.stack
  · intro q
    have l := h (preg_of q) (by cases q <;> rfl) (preg_of_data q).2.2.1
    rcases ag.data q with e|e
    · exact .inl e
    · rw [e]; exact l

theorem lessdef_split {v lo hi : Val} (l : Lessdef (Val.loword v) lo) (h : Lessdef (Val.hiword v) hi)
    {rs rs' : Regset} {a b : Ireg} (ea : rs' (IR a) = hi) (eb : rs' (IR b) = lo)
    (rest : ∀ q, if_preg q = true → q ≠ IR IR14 → q ≠ IR a → q ≠ IR b → rs' q = rs q) :
    Meets (set_res (.BR_splitlong (.BR (IR a)) (.BR (IR b))) v rs) rs' := by
  intro q ok n14
  simp only [set_res]
  by_cases hb : q = IR b
  · subst hb; rw [set_same,eb]; exact l
  rw [set_other _ _ _ _ hb]
  by_cases ha : q = IR a
  · subst ha; rw [set_same,ea]; exact h
  rw [set_other _ _ _ _ ha,rest q ok n14 ha hb]; exact .inr rfl

/-! ## Instructions -/

variable [Offsets] [Caller] {cfg : Config} {te xe : Genv Asm.Fundef} {fb : Block} {f xf : Function} {rs rs' : Regset}
  {m m' : Mem} {c k x : Code} {i : Instruction} {n j : Nat}

/-- An instruction that only expansion introduces. -/
theorem At.extra (H : Here cfg te xe fb f xf) (a : At xf fb n rs (i :: k))
    (mv : ∀ r : Regs, r.move i = none) (fr : frames i = false) (ju : jumps i = false) {out : Regset}
    (e : exec_expanded cfg xf i rs m = some ⟨nextinstr out,m'⟩) (pc : out PC = rs PC) :
    Seg cfg xe 1 rs m (nextinstr out) m' ∧ At xf fb (n+1) (nextinstr out) k := by
  refine ⟨a.step H (by cases i <;> first | rfl | cases ju) fun odd => ⟨fun _ => Vundef,?_⟩,a.next (by rw [nextinstr,set_same,pc])⟩
  exact exec_only (cfg := cfg) (xe := xe) (r := ⟨rs,odd⟩) (mv _) fr ju e

theorem next_set_ir {r q : Ireg} {v : Val} (h : q ≠ r) : nextinstr (Asm.set rs (IR r) v) (IR q) = rs (IR q) :=
  set_other rs (IR r) v (IR q) (fun e => h (Preg.IR.inj e))
theorem next_set_cr {r : Ireg} {b : Crbit} {v : Val} : nextinstr (Asm.set rs (IR r) v) (CR b) = rs (CR b) := rfl

@[simp] theorem next_ir {r : Ireg} : nextinstr rs (IR r) = rs (IR r) := rfl
@[simp] theorem next_fr {r : Freg} : nextinstr rs (FR r) = rs (FR r) := rfl
@[simp] theorem next_cr {r : Crbit} : nextinstr rs (CR r) = rs (CR r) := rfl
@[simp] theorem nf_ir {r : Ireg} : nextinstr_nf rs (IR r) = rs (IR r) := rfl
@[simp] theorem nf_fr {r : Freg} : nextinstr_nf rs (FR r) = rs (FR r) := rfl

@[simp] theorem add_flags_ir {a b : Val} {r : Ireg} : addFlags rs a b (IR r) = rs (IR r) := by
  unfold addFlags; split <;> rfl
@[simp] theorem add_flags_fr {a b : Val} {r : Freg} : addFlags rs a b (FR r) = rs (FR r) := by
  unfold addFlags; split <;> rfl
@[simp] theorem add_flags_pc {a b : Val} : addFlags rs a b PC = rs PC := by
  unfold addFlags; split <;> rfl
@[simp] theorem sub_flags_ir {a b : Val} {r : Ireg} : subFlags rs a b (IR r) = rs (IR r) := rfl
@[simp] theorem sub_flags_fr {a b : Val} {r : Freg} : subFlags rs a b (FR r) = rs (FR r) := rfl
@[simp] theorem sub_flags_pc {a b : Val} : subFlags rs a b PC = rs PC := rfl

/-- What the code for a 64-bit result does. -/
structure Halves (cfg : Config) (xe : Genv Asm.Fundef) (xf : Function) (fb : Block) (n : Nat) (rs : Regset)
    (m : Mem) (x k : Code) (lo hi : Ireg) (vlo vhi : Val) (rs' : Regset) : Prop where
  run : Seg cfg xe x.length rs m rs' m
  here : At xf fb (n + x.length) rs' k
  low : rs' (IR lo) = vlo
  high : rs' (IR hi) = vhi
  rest : ∀ q, if_preg q = true → q ≠ IR lo → q ≠ IR hi → q ≠ IR IR14 → rs' q = rs q

/-- The low half goes through `IR14` if its register is still needed. -/
theorem withLow_run (H : Here cfg te xe fb f xf) {t : Bool} {lo hi : Ireg} {emit : Ireg → Code} {vlo vhi : Val}
    (hh : hi ≠ IR14) (ne : hi ≠ lo) (a : At xf fb n rs (withLow t lo emit ++ k))
    (run : ∀ r, (r = IR14 ∨ r = lo ∧ t = false) → ∀ k, At xf fb n rs (emit r ++ k) →
      ∃ rs', Halves cfg xe xf fb n rs m (emit r) k r hi vlo vhi rs') :
    ∃ rs', Halves cfg xe xf fb n rs m (withLow t lo emit) k lo hi vlo vhi rs' := by
  unfold withLow at a ⊢
  split at a
  next h =>
    rw [if_pos h]
    rw [List.append_assoc] at a
    obtain ⟨r₁,h₁⟩ := run IR14 (.inl rfl) _ a
    have e : exec_instr cfg xe.symbols xf (Pmov lo (SOreg IR14)) r₁ m =
        some ⟨nextinstr_nf (set r₁ (IR lo) (r₁ (IR IR14))),m⟩ := rfl
    obtain ⟨s,b⟩ := h₁.here.plain H rfl e rfl
    refine ⟨nextinstr_nf (set r₁ (IR lo) (r₁ (IR IR14))),?_,?_,?_,?_,?_⟩
    · rw [List.length_append]; exact h₁.run.trans s
    · rw [List.length_append,← Nat.add_assoc]; exact b
    · simp [h₁.low]
    · simp [ne,h₁.high]
    · intro q ok a₁ a₂ a₃
      have e := h₁.rest q ok a₃ a₂ a₃
      cases q <;> first | (cases ok; done) | (simp only [nf_ir,nf_fr]; rw [set_other _ _ _ _ a₁]; exact e)
  next h =>
    rw [if_neg h]
    exact run lo (.inr ⟨rfl,by simpa using h⟩) _ a

/-- Data registers and the program counter stay. -/
def Calmly (g : Regset → Regset) : Prop := ∀ rs q, if_preg q = true ∨ q = PC → g rs q = rs q

theorem calm_id : Calmly id := fun _ _ _ => rfl
theorem calm_flags : Calmly undef_flags := by
  rintro rs q (ok|rfl)
  · cases q <;> first | rfl | cases ok
  · rfl

/-- Two instructions, the first for the low half. -/
theorem halves_two (H : Here cfg te xe fb f xf) {i₁ i₂ : Instruction} {lo hi : Ireg} {vlo vhi : Val}
    {o₁ : Regset} {g : Regset → Regset} (calm : Calmly g) (ne : lo ≠ hi) (a : At xf fb n rs ([i₁,i₂] ++ k))
    (mv₁ : ∀ r : Regs, r.move i₁ = none) (fr₁ : frames i₁ = false) (ju₁ : jumps i₁ = false)
    (mv₂ : ∀ r : Regs, r.move i₂ = none) (fr₂ : frames i₂ = false) (ju₂ : jumps i₂ = false)
    (e₁ : exec_expanded cfg xf i₁ rs m = some ⟨nextinstr (set o₁ (IR lo) vlo),m⟩)
    (e₂ : exec_expanded cfg xf i₂ (nextinstr (set o₁ (IR lo) vlo)) m =
      some ⟨nextinstr (g (set (nextinstr (set o₁ (IR lo) vlo)) (IR hi) vhi)),m⟩)
    (pc : o₁ PC = rs PC) (keep : ∀ q, if_preg q = true → o₁ q = rs q) :
    ∃ rs', Halves cfg xe xf fb n rs m [i₁,i₂] k lo hi vlo vhi rs' := by
  obtain ⟨s₁,a₁⟩ := a.extra H mv₁ fr₁ ju₁ e₁ (by simp [pc])
  obtain ⟨s₂,a₂⟩ := a₁.extra H mv₂ fr₂ ju₂ e₂ (by rw [calm _ _ (.inr rfl)]; simp)
  refine ⟨_,s₁.trans s₂,a₂,?_,?_,?_⟩
  · rw [next_ir,calm _ _ (.inl rfl),set_other _ _ _ _ (by simpa using ne),next_ir,set_same]
  · rw [next_ir,calm _ _ (.inl rfl),set_same]
  · intro q ok l h _
    have e := keep q ok
    have c : ∀ rs, g rs q = rs q := fun rs => calm rs q (.inl ok)
    cases q <;> first
      | (cases ok; done)
      | (simp only [next_ir,next_fr]; rw [c,set_other _ _ _ _ h]; simp only [next_ir,next_fr]
         rw [set_other _ _ _ _ l]; exact e)

/-- What both instructions of a pair satisfy for every choice of the low
    register. -/
structure Pair (cfg : Config) (xf : Function) (rs : Regset) (m : Mem) (t : Bool) (lo hi : Ireg)
    (i₁ i₂ : Ireg → Instruction) (o₁ : Regset) (vlo vhi : Val) (g : Regset → Regset := id) : Prop where
  shape₁ : ∀ r, (∀ s : Regs, s.move (i₁ r) = none) ∧ frames (i₁ r) = false ∧ jumps (i₁ r) = false
  shape₂ : ∀ r, (∀ s : Regs, s.move (i₂ r) = none) ∧ frames (i₂ r) = false ∧ jumps (i₂ r) = false
  first : ∀ r, exec_expanded cfg xf (i₁ r) rs m = some ⟨nextinstr (set o₁ (IR r) vlo),m⟩
  second : ∀ r, (r = IR14 ∨ r = lo ∧ t = false) → exec_expanded cfg xf (i₂ r) (nextinstr (set o₁ (IR r) vlo)) m =
      some ⟨nextinstr (g (set (nextinstr (set o₁ (IR r) vlo)) (IR hi) vhi)),m⟩
  pc : o₁ PC = rs PC
  keep : ∀ q, if_preg q = true → o₁ q = rs q

theorem Pair.run (H : Here cfg te xe fb f xf) {t : Bool} {lo hi : Ireg} {i₁ i₂ : Ireg → Instruction}
    {o₁ : Regset} {vlo vhi : Val} {g : Regset → Regset} (p : Pair cfg xf rs m t lo hi i₁ i₂ o₁ vlo vhi g) (calm : Calmly g)
    (hh : hi ≠ IR14) (ne : hi ≠ lo) (a : At xf fb n rs (withLow t lo (fun r => [i₁ r,i₂ r]) ++ k)) :
    ∃ rs', Halves cfg xe xf fb n rs m (withLow t lo fun r => [i₁ r,i₂ r]) k lo hi vlo vhi rs' := by
  refine withLow_run H hh ne a fun r hr k a => ?_
  have r1 : r ≠ hi := by
    rcases hr with rfl|⟨rfl,_⟩
    · exact hh.symm
    · exact ne.symm
  exact halves_two H calm r1 a (p.shape₁ r).1 (p.shape₁ r).2.1 (p.shape₁ r).2.2 (p.shape₂ r).1 (p.shape₂ r).2.1
    (p.shape₂ r).2.2 (p.first r) (p.second r hr) p.pc p.keep

/-! ## Builtins -/

theorem mapM_one {A B : Type} {g : A → Option B} {a : A} {l : List B} (h : [a].mapM g = some l) :
    ∃ b, g a = some b ∧ l = [b] := by
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def] at h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  cases h; exact ⟨b,hb,rfl⟩

theorem mapM_two {A B : Type} {g : A → Option B} {a a' : A} {l : List B} (h : [a,a'].mapM g = some l) :
    ∃ b b', g a = some b ∧ g a' = some b' ∧ l = [b,b'] := by
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.pure_def] at h
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b',hb',h⟩ := Option.bind_eq_some_iff.mp h
  cases b' with
  | nil => simp [Option.bind_eq_some_iff] at hb'
  | cons b' l =>
    obtain ⟨u,hu,hb'⟩ := Option.bind_eq_some_iff.mp hb'
    cases hb'; cases h
    exact ⟨b,_,hb,hu,rfl⟩

private theorem long_arg {g : Symbols} {sp v : Val} {h l : Ireg}
    (e : eval_builtin_arg cfg g rs sp m (.BA_splitlong (.BA (IR h)) (.BA (IR l))) = some v) :
    v = Val.longofwords (rs (IR h)) (rs (IR l)) := by
  simp only [eval_builtin_arg,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at e
  exact (Option.some.inj e).symm

theorem not_ra {r : Ireg} (h : Data (IR r)) : r ≠ IR14 := fun e => h.2.2.1 (by rw [e]; rfl)

/-- The code `x` computes the builtin `b`. -/
def Computes (cfg : Config) (xe : Genv Asm.Fundef) (xf : Function) (fb : Block) (n : Nat) (rs : Regset) (m : Mem)
    (k x : Code) (b : standard_builtin) (args : List Arg) (res : Result) : Prop :=
  ∀ (g : Symbols) (sp : Val) (vs : List Val) (v : Val), (∀ a ∈ args, DataArg a) → DataRes res →
    args.mapM (eval_builtin_arg cfg g rs sp m) = some vs → Builtins.function cfg b vs = some v →
    At xf fb n rs (x ++ k) →
    ∃ rs', Seg cfg xe x.length rs m rs' m ∧ At xf fb (n + x.length) rs' k ∧ Meets (set_res res v rs) rs'

private theorem addl_pair {hh hl kk kl ra rb : Ireg} (h₁ : hh ≠ IR14) (h₂ : kk ≠ IR14) :
    Pair cfg xf rs m (rb == hh || rb == kk) rb ra (fun r => Padds r hl (SOreg kl)) (fun r => Padc ra hh (SOreg kk))
    (addFlags rs (rs (IR hl)) (rs (IR kl))) (Val.add (rs (IR hl)) (rs (IR kl)))
    (Val.add (Val.add (rs (IR hh)) (rs (IR kk))) (addFlags rs (rs (IR hl)) (rs (IR kl)) (CR .CC))) := by
    refine ⟨fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => rfl,?_,
    add_flags_pc,by intro q ok; cases q <;> first | (cases ok; done) | simp⟩
    intro r hr
    have r2 : hh ≠ r ∧ kk ≠ r := by
      rcases hr with rfl|⟨rfl,e⟩
      · exact ⟨h₁,h₂⟩
      · simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at e
        exact ⟨Ne.symm e.1,Ne.symm e.2⟩
    refine congrArg (fun v => some (⟨nextinstr (Asm.set _ (IR ra) v),m⟩ : Asm.State)) ?_
    change Val.add (Val.add (nextinstr (Asm.set _ (IR r) _) (IR hh)) (nextinstr (Asm.set _ (IR r) _) (IR kk))) (nextinstr (Asm.set _ (IR r) _) (CR .CC)) = _
    rw [next_set_ir r2.1,next_set_ir r2.2,next_set_cr,add_flags_ir,add_flags_ir]

private theorem addl_run (H : Here cfg te xe fb f xf) {hh hl kk kl ra rb : Ireg} (ne : ra ≠ rb) :
    Computes cfg xe xf fb n rs m k (withLow (rb == hh || rb == kk) rb fun r => [Padds r hl (SOreg kl),Padc ra hh (SOreg kk)])
      .BI_addl [.BA_splitlong (.BA (IR hh)) (.BA (IR hl)),.BA_splitlong (.BA (IR kk)) (.BA (IR kl))]
      (.BR_splitlong (.BR (IR ra)) (.BR (IR rb))) := by
  intro g sp vs v da dr ev fn a
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,DataArg] at da
  simp only [DataRes] at dr
  obtain ⟨v₁,v₂,e₁,e₂,rfl⟩ := mapM_two ev
  cases long_arg e₁; cases long_arg e₂
  cases fn
  have p := addl_pair (cfg := cfg) (xf := xf) (rs := rs) (m := m) (hl := hl) (ra := ra) (rb := rb) (kl := kl)
    (not_ra da.1.1) (not_ra da.2.1)
  obtain ⟨rs',o⟩ := p.run H calm_id (not_ra dr.1) ne a
  refine ⟨rs',o.run,o.here,lessdef_split ?_ ?_ o.high o.low
    fun q ok n14 na nb => o.rest q ok nb na n14⟩
  · cases rs (IR hh) <;> cases rs (IR hl) <;> cases rs (IR kk) <;> cases rs (IR kl) <;> first
      | exact .inl rfl
      | (refine .inr ?_; simp only [Upper.Val.addl,Val.longofwords,carry_add,Val.loword,I64.lo_ofwords,Val.add])
  · cases rs (IR hh) <;> cases rs (IR hl) <;> cases rs (IR kk) <;> cases rs (IR kl) <;> first
      | exact .inl rfl
      | (refine .inr ?_; simp only [Upper.Val.addl,Val.longofwords,carry_add,Val.hiword,I64.hi_ofwords,Val.add,
          addFlags,set_flags])

private theorem subl_pair {hh hl kk kl ra rb : Ireg} (h₁ : hh ≠ IR14) (h₂ : kk ≠ IR14) :
    Pair cfg xf rs m (rb == hh || rb == kk) rb ra (fun r => Psubs r hl (SOreg kl)) (fun r => Psbc ra hh (SOreg kk))
    (subFlags rs (rs (IR hl)) (rs (IR kl))) (Val.sub (rs (IR hl)) (rs (IR kl)))
    (subCarry (rs (IR hh)) (rs (IR kk)) (subFlags rs (rs (IR hl)) (rs (IR kl)) (CR .CC))) := by
    refine ⟨fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => rfl,?_,
    rfl,by intro q ok; cases q <;> first | (cases ok; done) | rfl⟩
    intro r hr
    have r2 : hh ≠ r ∧ kk ≠ r := by
      rcases hr with rfl|⟨rfl,e⟩
      · exact ⟨h₁,h₂⟩
      · simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at e
        exact ⟨Ne.symm e.1,Ne.symm e.2⟩
    refine congrArg (fun v => some (⟨nextinstr (Asm.set _ (IR ra) v),m⟩ : Asm.State)) ?_
    change subCarry (nextinstr (Asm.set _ (IR r) _) (IR hh)) (nextinstr (Asm.set _ (IR r) _) (IR kk)) (nextinstr (Asm.set _ (IR r) _) (CR .CC)) = _
    rw [next_set_ir r2.1,next_set_ir r2.2,next_set_cr,sub_flags_ir,sub_flags_ir]

private theorem subl_run (H : Here cfg te xe fb f xf) {hh hl kk kl ra rb : Ireg} (ne : ra ≠ rb) :
    Computes cfg xe xf fb n rs m k (withLow (rb == hh || rb == kk) rb fun r => [Psubs r hl (SOreg kl),Psbc ra hh (SOreg kk)])
      .BI_subl [.BA_splitlong (.BA (IR hh)) (.BA (IR hl)),.BA_splitlong (.BA (IR kk)) (.BA (IR kl))]
      (.BR_splitlong (.BR (IR ra)) (.BR (IR rb))) := by
  intro g sp vs v da dr ev fn a
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,DataArg] at da
  simp only [DataRes] at dr
  obtain ⟨v₁,v₂,e₁,e₂,rfl⟩ := mapM_two ev
  cases long_arg e₁; cases long_arg e₂
  cases fn
  have p := subl_pair (cfg := cfg) (xf := xf) (rs := rs) (m := m) (hl := hl) (ra := ra) (rb := rb) (kl := kl)
    (not_ra da.1.1) (not_ra da.2.1)
  obtain ⟨rs',o⟩ := p.run H calm_id (not_ra dr.1) ne a
  refine ⟨rs',o.run,o.here,lessdef_split ?_ ?_ o.high o.low
    fun q ok n14 na nb => o.rest q ok nb na n14⟩
  · cases rs (IR hh) <;> cases rs (IR hl) <;> cases rs (IR kk) <;> cases rs (IR kl) <;> first
      | exact .inl rfl
      | (refine .inr ?_; simp only [Upper.Val.subl,Val.longofwords,carry_sub,Val.loword,I64.lo_ofwords,Val.sub])
  · cases rs (IR hh) <;> cases rs (IR hl) <;> cases rs (IR kk) <;> cases rs (IR kl) <;> first
      | exact .inl rfl
      | (refine .inr ?_
         simp only [Upper.Val.subl,Val.longofwords,carry_sub,Val.hiword,I64.hi_ofwords,
           subFlags,compare_int,set_flags,subCarry,Val.cmpu,Val.cmpu_bool,Val.sub,Vone]
         split <;> simp_all [Val.of_optbool,Val.sub,Vtrue,Vfalse])

private theorem negl_pair {hh hl ra rb : Ireg} (h₁ : hh ≠ IR14) :
    Pair cfg xf rs m (rb == hh) rb ra (fun r => Prsbs r hl (SOimm 0)) (fun r => Prsc ra hh (SOimm 0))
    (subFlags rs (Vint 0) (rs (IR hl))) (Val.sub (Vint 0) (rs (IR hl)))
    (subCarry (Vint 0) (rs (IR hh)) (subFlags rs (Vint 0) (rs (IR hl)) (CR .CC))) undef_flags := by
    refine ⟨fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => rfl,?_,
    rfl,by intro q ok; cases q <;> first | (cases ok; done) | rfl⟩
    intro r hr
    have r2 : hh ≠ r := by
      rcases hr with rfl|⟨rfl,e⟩
      · exact h₁
      · simp only [beq_eq_false_iff_ne] at e
        exact Ne.symm e
    refine congrArg (fun v => some (⟨nextinstr (undef_flags (Asm.set _ (IR ra) v)),m⟩ : Asm.State)) ?_
    change subCarry (Vint 0) (nextinstr (Asm.set _ (IR r) _) (IR hh)) (nextinstr (Asm.set _ (IR r) _) (CR .CC)) = _
    rw [next_set_ir r2,next_set_cr,sub_flags_ir]

private theorem negl_run (H : Here cfg te xe fb f xf) {hh hl ra rb : Ireg} (ne : ra ≠ rb) :
    Computes cfg xe xf fb n rs m k (withLow (rb == hh) rb fun r => [Prsbs r hl (SOimm 0),Prsc ra hh (SOimm 0)])
      .BI_negl [.BA_splitlong (.BA (IR hh)) (.BA (IR hl))]
      (.BR_splitlong (.BR (IR ra)) (.BR (IR rb))) := by
  intro g sp vs v da dr ev fn a
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq,DataArg] at da
  simp only [DataRes] at dr
  obtain ⟨v₁,e₁,rfl⟩ := mapM_one ev
  cases long_arg e₁
  have p := negl_pair (cfg := cfg) (xf := xf) (rs := rs) (m := m) (hl := hl) (ra := ra) (rb := rb)
    (not_ra da.1)
  obtain ⟨rs',o⟩ := p.run H calm_flags (not_ra dr.1) ne a
  have shape : v = .Vundef ∨
      ∃ p q, rs (IR hh) = Vint p ∧ rs (IR hl) = Vint q ∧ v = Vlong (I64.neg (I64.ofwords p q)) := by
    revert fn
    cases rs (IR hh) <;> cases rs (IR hl) <;> intro fn <;> cases fn <;> first
      | exact .inl rfl
      | exact .inr ⟨_,_,rfl,rfl,rfl⟩
  rcases shape with rfl|⟨p,q,ep,eq,rfl⟩
  · exact ⟨rs',o.run,o.here,lessdef_split (.inl rfl) (.inl rfl) o.high o.low
      fun q ok n14 na nb => o.rest q ok nb na n14⟩
  refine ⟨rs',o.run,o.here,lessdef_split ?_ ?_ o.high o.low
    fun q ok n14 na nb => o.rest q ok nb na n14⟩
  · refine .inr ?_
    rw [eq]
    simp only [neg_sub,carry_sub,Val.loword,I64.lo_ofwords,Val.sub]
  · refine .inr ?_
    rw [ep,eq]
    simp only [neg_sub,carry_sub,Val.hiword,I64.hi_ofwords,
      subFlags,compare_int,set_flags,subCarry,Val.cmpu,Val.cmpu_bool,Val.sub,Vone]
    split <;> simp_all [Val.of_optbool,Val.sub,Vtrue,Vfalse]

private theorem mull_run (H : Here cfg te xe fb f xf) {rx ry ra rb : Ireg} (ne : ra ≠ rb) :
    Computes cfg xe xf fb n rs m k ([Pumull rb ra rx ry])
      .BI_mull [.BA (IR rx),.BA (IR ry)]
      (.BR_splitlong (.BR (IR ra)) (.BR (IR rb))) := by
  intro g sp vs v da dr ev fn a
  obtain ⟨v₁,v₂,e₁,e₂,rfl⟩ := mapM_two ev
  cases e₁; cases e₂; cases fn
  have e : exec_instr cfg xe.symbols xf (Pumull rb ra rx ry) rs m = some ⟨nextinstr (set
    (set rs (IR rb) (Val.mul (rs (IR rx)) (rs (IR ry))))
    (IR ra) (Val.mulhu (rs (IR rx)) (rs (IR ry)))),m⟩ := rfl
  obtain ⟨s,b⟩ := a.plain H rfl e (by simp [nextinstr])
  refine ⟨_,s,b,lessdef_split (lo := Val.mul (rs (IR rx)) (rs (IR ry)))
    (hi := Val.mulhu (rs (IR rx)) (rs (IR ry))) ?_ ?_ ?_ ?_ ?_⟩
  · cases rs (IR rx) <;> cases rs (IR ry) <;> first
      | exact .inl rfl
      | (refine .inr ?_; simp only [Upper.Val.mull',Val.loword,I64.mul'_mulhu,I64.lo_ofwords,Val.mul])
  · cases rs (IR rx) <;> cases rs (IR ry) <;> first
      | exact .inl rfl
      | (refine .inr ?_; simp only [Upper.Val.mull',Val.hiword,I64.mul'_mulhu,I64.hi_ofwords,Val.mulhu])
  · simp
  · rw [next_ir,set_other _ _ _ _ (by simpa using Ne.symm ne),set_same]
  · intro q ok _ na nb
    cases q <;> first
      | (cases ok; done)
      | (simp only [next_ir,next_fr]; rw [set_other _ _ _ _ na,set_other _ _ _ _ nb])

private theorem bswap_run (H : Here cfg te xe fb f xf) {rx ry : Ireg} :
    Computes cfg xe xf fb n rs m k ([Prev ry rx])
      .BI_i32_bswap [.BA (IR rx)]
      (.BR (IR ry)) := by
  intro g sp vs v da dr ev fn a
  obtain ⟨v₁,e₁,rfl⟩ := mapM_one ev
  cases e₁
  obtain ⟨s,b⟩ := a.extra H (m := m) (m' := m) (out := set rs (IR ry) (onInt byteswap (rs (IR rx))))
    (fun _ => rfl) rfl rfl rfl (by simp)
  refine ⟨_,s,b,?_⟩
  have ev : v = onInt byteswap (rs (IR rx)) := by
    revert fn; cases rs (IR rx) <;> intro fn <;> cases fn <;> first
      | rfl
      | exact congrArg (fun x => Vint (I32.repr x)) (reversed cfg ..)
  subst ev
  exact .of_eq fun q ok _ => by cases q <;> first | (cases ok; done) | rfl

/-- The low half of a word in reversed order is the high half of the reversed word. -/
theorem byteswap_half (n : Int32) :
    I32.shru (byteswap n) 16 = I32.repr (decode_int (encode_int 2 (I32.unsigned n)).reverse) := by
  have rev : ∀ l : List Byte, rev_if_be l = l := fun _ => rfl
  have pos : 0 ≤ I32.unsigned n % 65536 ∧ I32.unsigned n % 65536 < 2 ^ (2 * 8) := by
    have e : (2:Int)^(2*8) = 65536 := by decide
    omega
  have low : bytes_of_int 2 (I32.unsigned n) = bytes_of_int 2 (I32.unsigned n % 65536) := by
    have h := bytes_of_int_append 0 (I32.unsigned n / 65536) 2 (I32.unsigned n % 65536) pos
    have e : (2:Int)^(2*8) = 65536 := by decide
    rw [e] at h
    simpa only [bytes_of_int,List.append_nil,show I32.unsigned n % 65536 + I32.unsigned n / 65536 * 65536 =
      I32.unsigned n by omega] using h
  have split : bytes_of_int 4 (I32.unsigned n) =
      bytes_of_int 2 (I32.unsigned n % 65536) ++ bytes_of_int 2 (I32.unsigned n / 65536) := by
    have h := bytes_of_int_append 2 (I32.unsigned n / 65536) 2 (I32.unsigned n % 65536) pos
    have e : (2:Int)^(2*8) = 65536 := by decide
    rw [e] at h
    rw [← h]
    congr 1
    omega
  have a := int_of_bytes_range (bytes_of_int 2 (I32.unsigned n / 65536)).reverse
  have b := int_of_bytes_range (bytes_of_int 2 (I32.unsigned n % 65536)).reverse
  simp only [List.length_reverse,length_bytes_of_int] at a b
  have e : (2:Int)^(2*8) = 65536 := by decide
  rw [e] at a b
  simp only [byteswap,decode_int,encode_int,rev]
  rw [low,split,List.reverse_append,int_of_bytes_append,List.length_reverse,length_bytes_of_int,e]
  generalize int_of_bytes (bytes_of_int 2 (I32.unsigned n / 65536)).reverse = x at a ⊢
  generalize int_of_bytes (bytes_of_int 2 (I32.unsigned n % 65536)).reverse = y at b ⊢
  rw [I32.shru_div_two_p,I32.unsigned_repr _ (by omega) (by
    have : I32.max_unsigned = 4294967295 := by decide
    omega)]
  congr 1
  rw [show ((2 ^ (16 : Int32).toNat : Nat) : Int) = 65536 by decide]
  omega

private theorem set_again {r : Ireg} {v w : Val} {q : Preg} (ok : if_preg q = true) :
    nextinstr_nf (set (nextinstr (set rs (IR r) v)) (IR r) w) q = set rs (IR r) w q := by
  cases q with
  | IR a => by_cases e : a = r <;> simp [nextinstr_nf,nextinstr,undef_flags,Asm.set,e]
  | FR a => rfl
  | CR _ | PC => cases ok

private theorem bswap16_run (H : Here cfg te xe fb f xf) {rx ry : Ireg} :
    Computes cfg xe xf fb n rs m k ([Prev ry rx,Pmov ry (SOlsr ry 16)])
      .BI_i16_bswap [.BA (IR rx)]
      (.BR (IR ry)) := by
  intro g sp vs v da dr ev fn a
  obtain ⟨v₁,e₁,rfl⟩ := mapM_one ev
  cases e₁
  have ra : ry ≠ IR14 := not_ra dr
  obtain ⟨s,b⟩ := a.extra H (m := m) (m' := m) (out := set rs (IR ry) (onInt byteswap (rs (IR rx))))
    (fun _ => rfl) rfl rfl rfl (by simp)
  have e' : exec_instr cfg xe.symbols xf (Pmov ry (SOlsr ry 16)) (nextinstr (set rs (IR ry) (onInt byteswap (rs (IR rx))))) m =
      some ⟨nextinstr_nf (set (nextinstr (set rs (IR ry) (onInt byteswap (rs (IR rx))))) (IR ry)
        (Val.shru (onInt byteswap (rs (IR rx))) (Vint 16))),m⟩ := by
    refine congrArg (fun v => some (⟨nextinstr_nf (Asm.set _ (IR ry) (Val.shru v (Vint 16))),m⟩ : Asm.State)) ?_
    rw [next_ir,set_same]
  obtain ⟨s',b'⟩ := b.plain H rfl e' rfl
  refine ⟨_,s.trans s',b',?_⟩
  have ev : v = Val.shru (onInt byteswap (rs (IR rx))) (Vint 16) := by
    revert fn; cases rs (IR rx) <;> intro fn <;> cases fn <;> first
      | rfl
      | (simp only [onInt,Val.shru]
         rw [if_pos (by decide),byteswap_half]
         exact congrArg (fun x => Vint (I32.repr x)) (reversed cfg ..))
  subst ev
  exact .of_eq fun q ok _ => set_again ok

private theorem bswap64_pair {hh hl ra rb : Ireg} (h₁ : hl ≠ IR14) :
    Pair cfg xf rs m (rb == hl) rb ra (fun r => Prev r hh) (fun r => Prev ra hl)
    (rs) (onInt byteswap (rs (IR hh)))
    (onInt byteswap (rs (IR hl))) := by
    refine ⟨fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => ⟨fun _ => rfl,rfl,rfl⟩,fun _ => rfl,?_,rfl,fun _ _ => rfl⟩
    intro r hr
    have r2 : hl ≠ r := by
      rcases hr with rfl|⟨rfl,e⟩
      · exact h₁
      · simp only [beq_eq_false_iff_ne] at e
        exact Ne.symm e
    refine congrArg (fun v => some (⟨nextinstr (Asm.set _ (IR ra) v),m⟩ : Asm.State)) ?_
    change onInt byteswap (nextinstr (Asm.set _ (IR r) _) (IR hl)) = _
    rw [next_set_ir r2]

private theorem bswap64_run (H : Here cfg te xe fb f xf) {hh hl ra rb : Ireg} (ne : ra ≠ rb) :
    Computes cfg xe xf fb n rs m k (withLow (rb == hl) rb fun r => [Prev r hh,Prev ra hl])
      .BI_i64_bswap [.BA_splitlong (.BA (IR hh)) (.BA (IR hl))]
      (.BR_splitlong (.BR (IR ra)) (.BR (IR rb))) := by
  intro g sp vs v da dr ev fn a
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq,DataArg] at da
  simp only [DataRes] at dr
  obtain ⟨v₁,e₁,rfl⟩ := mapM_one ev
  cases long_arg e₁
  have p := bswap64_pair (cfg := cfg) (xf := xf) (rs := rs) (m := m) (hh := hh) (ra := ra) (rb := rb)
    (not_ra da.2)
  obtain ⟨rs',o⟩ := p.run H calm_id (not_ra dr.1) ne a
  have shape : v = .Vundef ∨ ∃ p q, rs (IR hh) = Vint p ∧ rs (IR hl) = Vint q ∧
      v = Vlong (I64.repr (decode_int (encode_int 8 (I64.unsigned (I64.ofwords p q))).reverse)) := by
    revert fn
    cases rs (IR hh) <;> cases rs (IR hl) <;> intro fn <;> cases fn <;> first
      | exact .inl rfl
      | exact .inr ⟨_,_,rfl,rfl,congrArg (fun x => Vlong (I64.repr x)) (reversed cfg ..)⟩
  rcases shape with rfl|⟨p,q,ep,eq,rfl⟩
  · exact ⟨rs',o.run,o.here,lessdef_split (.inl rfl) (.inl rfl) o.high o.low
      fun q ok n14 na nb => o.rest q ok nb na n14⟩
  refine ⟨rs',o.run,o.here,lessdef_split ?_ ?_ o.high o.low
    fun q ok n14 na nb => o.rest q ok nb na n14⟩
  · refine .inr ?_
    rw [ep,swap_words,I64.lo_ofwords,I64.hi_ofwords]
    simp only [Val.loword,I64.lo_ofwords,onInt]
  · refine .inr ?_
    rw [eq,swap_words,I64.lo_ofwords,I64.hi_ofwords]
    simp only [Val.hiword,I64.hi_ofwords,onInt]

private theorem fsqrt_run (H : Here cfg te xe fb f xf) {rx ry : Freg} :
    Computes cfg xe xf fb n rs m k ([Pfsqrt ry rx])
      .BI_fsqrt [.BA (FR rx)]
      (.BR (FR ry)) := by
  intro g sp vs v da dr ev fn a
  obtain ⟨v₁,e₁,rfl⟩ := mapM_one ev
  cases e₁
  obtain ⟨s,b⟩ := a.extra H (m := m) (m' := m) (out := set rs (FR ry) (match rs (FR rx) with
    | .Vfloat x => .Vfloat (Target.fp64.sqrt cfg.target x)
    | _ => .Vundef)) (fun _ => rfl) rfl rfl rfl (by simp)
  refine ⟨_,s,b,?_⟩
  have ev : v = (match rs (FR rx) with
    | .Vfloat x => .Vfloat (Target.fp64.sqrt cfg.target x)
    | _ => .Vundef : Val) := by
    revert fn; cases rs (FR rx) <;> intro fn <;> cases fn <;> rfl
  rw [ev]
  exact .of_eq fun q ok _ => by cases q <;> first | (cases ok; done) | rfl

/-- The code of `Inline.arith` computes the builtin. -/
theorem arith_run (H : Here cfg te xe fb f xf) {b : standard_builtin} {args : List Arg} {res : Result}
    (h : Inline.arith b args res = some x) : Computes cfg xe xf fb n rs m k x b args res := by
  unfold Inline.arith at h
  split at h
  · split at h <;> cases h
    next ne => exact addl_run H ne
  · split at h <;> cases h
    next ne => exact subl_run H ne
  · split at h <;> cases h
    next ne => exact negl_run H ne
  · split at h <;> cases h
    next ne => exact mull_run H ne
  · cases h; exact bswap16_run H
  · cases h; exact bswap_run H
  · split at h <;> cases h
    next ne => exact bswap64_run H ne
  · cases h; exact fsqrt_run H
  · cases h
    intro _ _ _ _ _ _ ev fn
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at ev
    subst ev
    cases fn
  · cases h

end LCC.ARM.Expanded
