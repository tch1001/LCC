/- Every ARM condition, operation and addressing mode that evaluates on the
   source values evaluates on injected ones, with an injected result. -/
import LCC.ARM.OpEval
import LCC.ARM.Injection
import LCC.ARM.Globalenvs
import LCC.ARM.Linear

namespace LCC.ARM
open Val

variable {j : Meminj} {x x' y y' z z' : Val} {xs ys : List Val} {m tm : Mem} {cfg : Config}

/-- `some` on the left forces an injected `some` on the right. -/
def OptInj (j : Meminj) (a b : Option Val) : Prop :=
  ∀ v, a = some v → ∃ w, b = some w ∧ Val.inject j v w

namespace EvalInject

theorem ok (h : Val.inject j x y) : OptInj j (some x) (some y) := by
  rintro v ⟨⟩; exact ⟨_, rfl, h⟩

theorem no {b : Option Val} : OptInj j none b := by rintro v ⟨⟩

/-- Total operations on numbers: equal numbers in, equal numbers out. -/
macro "scalar" : tactic => `(tactic| (intros; first
  | exact .undef _ | exact .int _ | exact .long _ | exact .float _ | exact .single _))

theorem add_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (add x y) (add x' y') := by
  cases h <;> cases g <;> try (first | exact .undef _ | exact .int _)
  · next map s =>
      refine .ptr _ _ _ _ _ map ?_
      rw [s, I32.add_assoc, I32.add_commut (I32.repr _), ← I32.add_assoc]
  · next map s _ =>
      refine .ptr _ _ _ _ _ map ?_
      rw [s, I32.add_assoc, I32.add_commut (I32.repr _), ← I32.add_assoc]

theorem sub_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (sub x y) (sub x' y') := by
  cases h <;> cases g <;> try (first | exact .undef _ | exact .int _)
  case ptr.int map s _ =>
    refine .ptr _ _ _ _ _ map ?_
    rw [s, I32.sub_add_l]
  case ptr.ptr map s _ _ _ _ _ map' s' =>
    simp only [sub]
    split
    · next e =>
      subst e
      rw [map] at map'; cases map'
      rw [if_pos rfl, s, s']
      have e : ∀ a b c : Int32, I32.sub (I32.add a c) (I32.add b c) = I32.sub a b := by
        intro a b c; simp only [I32.sub, I32.add]; bv_omega
      rw [e]; exact .int _
    · exact .undef _

macro "shifted" : tactic => `(tactic| first
  | exact .undef _ | exact .int _ | (split <;> first | exact .undef _ | exact .int _))

theorem shift_inj (s : Shift) (h : Val.inject j x x') :
    Val.inject j (eval_shift s x) (eval_shift s x') := by
  cases h <;> cases s <;> simp only [eval_shift, shl, shr, shru, Val.ror] <;> shifted

theorem shl_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (shl x y) (shl x' y') := by cases h <;> cases g <;> simp only [shl] <;> shifted
theorem shr_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (shr x y) (shr x' y') := by cases h <;> cases g <;> simp only [shr] <;> shifted
theorem shru_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (shru x y) (shru x' y') := by cases h <;> cases g <;> simp only [shru] <;> shifted

theorem mul_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (mul x y) (mul x' y') := by cases h <;> cases g <;> scalar
theorem mulhs_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (mulhs x y) (mulhs x' y') := by cases h <;> cases g <;> scalar
theorem mulhu_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (mulhu x y) (mulhu x' y') := by cases h <;> cases g <;> scalar
theorem and_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (Val.and x y) (Val.and x' y') := by cases h <;> cases g <;> scalar
theorem or_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (Val.or x y) (Val.or x' y') := by cases h <;> cases g <;> scalar
theorem xor_inj (h : Val.inject j x x') (g : Val.inject j y y') :
    Val.inject j (Val.xor x y) (Val.xor x' y') := by cases h <;> cases g <;> scalar
theorem notint_inj (h : Val.inject j x x') : Val.inject j (notint x) (notint x') := by
  cases h <;> scalar

theorem cmp_bool_inj {c : Comparison} {r : Bool} (h : Val.inject j x x') (g : Val.inject j y y')
    (e : cmp_bool c x y = some r) : cmp_bool c x' y' = some r := by
  cases h <;> cases g <;> first | exact e | simp [cmp_bool] at e
theorem cmpf_bool_inj {c : Comparison} {r : Bool} (h : Val.inject j x x') (g : Val.inject j y y')
    (e : cmpf_bool c x y = some r) : cmpf_bool c x' y' = some r := by
  cases h <;> cases g <;> first | exact e | simp [cmpf_bool] at e
theorem cmpfs_bool_inj {c : Comparison} {r : Bool} (h : Val.inject j x x') (g : Val.inject j y y')
    (e : cmpfs_bool c x y = some r) : cmpfs_bool c x' y' = some r := by
  cases h <;> cases g <;> first | exact e | simp [cmpfs_bool] at e
theorem not_inj {a b : Option Bool} {r : Bool} (h : ∀ r, a = some r → b = some r)
    (e : a.map (!·) = some r) : b.map (!·) = some r := by
  obtain ⟨s, e', rfl⟩ := Option.map_eq_some_iff.mp e
  rw [h s e']; rfl

theorem optbool_inj {a b : Option Bool} (h : ∀ r, a = some r → b = some r) :
    Val.inject j (of_optbool a) (of_optbool b) := by
  cases a with
  | none => exact .undef _
  | some r => rw [h r rfl]; cases r <;> constructor

theorem select_inj {a b : Option Bool} (t : Typ) (h : ∀ r, a = some r → b = some r)
    (hx : Val.inject j x x') (hy : Val.inject j y y') :
    Val.inject j (select a x y t) (select b x' y' t) := by
  cases a with
  | none => exact .undef _
  | some r =>
    rw [h r rfl]
    cases r
    · exact hy.normalize t
    · exact hx.normalize t

theorem option_inj {a b : Option Val} (h : ∀ v, a = some v → b = some v)
    (d : ∀ v, a = some v → Val.inject j v v) : OptInj j a b :=
  fun v e => ⟨v, h v e, d v e⟩

macro "nul " a:ident " => " t:term : tactic =>
  `(tactic| (rcases $a:ident with _|_ <;> first | exact no | exact $t))
macro "un " a:ident x:ident " => " t:term : tactic =>
  `(tactic| (rcases $a:ident with _|⟨$x:ident,_|_⟩ <;> first | exact no | exact $t))
macro "bin " a:ident x:ident y:ident " => " t:term : tactic =>
  `(tactic| (rcases $a:ident with _|⟨$x:ident,_|⟨$y:ident,_|_⟩⟩ <;> first | exact no | exact $t))
/-- Partial operations: both sides are the same number or the left is undefined. -/
macro "partialop " f:ident : tactic =>
  `(tactic| first
    | exact no
    | (refine option_inj (fun _ e => e) ?_
       intro v e
       simp only [$f:ident] at e
       repeat' split at e
       all_goals first
         | contradiction
         | (cases e; exact .int _)))

theorem map_ok {A : Type} (o : Option A) {g : A → Val} (h : ∀ a, Val.inject j (g a) (g a)) :
    OptInj j (o.map g) (o.map g) :=
  option_inj (fun _ e => e) fun v e => by
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp e; exact h a

end EvalInject
open EvalInject

/-- Pointer comparisons agree on injected values. This is all that operators
    need to know about the two memories. -/
def ComparesInjected (j : Meminj) (vp vp' : ValidPtr) : Prop :=
  ∀ {c : Comparison} {u u' v v' : Val} {r : Bool}, cmpu_bool vp c u v = some r →
    Val.inject j u u' → Val.inject j v v' → cmpu_bool vp' c u' v' = some r

theorem eval_condition_inject_of {vp vp' : ValidPtr} {c : Condition} {r : Bool}
    (mem : ComparesInjected j vp vp') (args : Val.inject_list j xs ys)
    (ev : eval_condition c xs vp = some r) : eval_condition c ys vp' = some r := by
  cases c <;> simp only [eval_condition] at ev ⊢ <;>
    rcases args with _|⟨hx,_|⟨hy,_|_⟩⟩ <;> try contradiction
  all_goals first
    | exact mem ev hx hy
    | exact mem ev hx (shift_inj _ hy)
    | exact mem ev hx (.int _)
    | exact cmp_bool_inj hx hy ev
    | exact cmp_bool_inj hx (shift_inj _ hy) ev
    | exact cmp_bool_inj hx (.int _) ev
    | exact cmpf_bool_inj hx hy ev
    | exact cmpf_bool_inj hx (.float _) ev
    | exact cmpfs_bool_inj hx hy ev
    | exact cmpfs_bool_inj hx (.single _) ev
    | exact not_inj (fun _ => cmpf_bool_inj hx hy) ev
    | exact not_inj (fun _ => cmpf_bool_inj hx (.float _)) ev
    | exact not_inj (fun _ => cmpfs_bool_inj hx hy) ev
    | exact not_inj (fun _ => cmpfs_bool_inj hx (.single _)) ev

theorem eval_condition_inject {c : Condition} {r : Bool} (mem : Inject j m tm)
    (args : Val.inject_list j xs ys)
    (ev : eval_condition c xs (Mem.valid_pointer m) = some r) :
    eval_condition c ys (Mem.valid_pointer tm) = some r :=
  eval_condition_inject_of mem.cmpu_bool args ev

theorem eval_addressing_inject {sp sp' v : Val} {addr : Addressing}
    (stack : Val.inject j sp sp') (args : Val.inject_list j xs ys)
    (ev : eval_addressing sp addr xs = some v) :
    ∃ w, eval_addressing sp' addr ys = some w ∧ Val.inject j v w := by
  revert ev
  suffices h : OptInj j (eval_addressing sp addr xs) (eval_addressing sp' addr ys) from h v
  cases addr <;> simp only [eval_addressing] <;>
    rcases args with _|⟨hx,_|⟨hy,_|_⟩⟩ <;> first
      | exact no
      | exact ok (add_inj hx (.int _))
      | exact ok (add_inj hx hy)
      | exact ok (add_inj hx (shift_inj _ hy))
      | exact ok (stack.offset _)

theorem eval_operation_inject_of {ge ge' : Symbols} {vp vp' : ValidPtr} {sp sp' v : Val}
    {op : Operation}
    (sym : ∀ id o, id ∈ globals_operation op →
      Val.inject j (symbol_address ge id o) (symbol_address ge' id o))
    (mem : ComparesInjected j vp vp')
    (stack : Val.inject j sp sp') (args : Val.inject_list j xs ys)
    (ev : eval_operation cfg ge sp op xs vp = some v) :
    ∃ w, eval_operation cfg ge' sp' op ys vp' = some w ∧ Val.inject j v w := by
  revert ev
  suffices h : OptInj j (eval_operation cfg ge sp op xs vp)
    (eval_operation cfg ge' sp' op ys vp') from h v
  have cond := fun c {xs ys} (a : Val.inject_list j xs ys) r e =>
    eval_condition_inject_of (c := c) (r := r) mem a e
  cases op <;> simp only [eval_operation]
  case Omove => un args hx => ok hx
  case Ointconst => nul args => ok (.int _)
  case Ofloatconst => nul args => ok (.float _)
  case Osingleconst => nul args => ok (.single _)
  case Oaddrsymbol s o =>
    refine (?_ : OptInj j _ _)
    nul args => ok (sym s o (by simp [globals_operation]))
  case Oaddrstack => nul args => ok (stack.offset _)
  case Ocast8signed => un args hx => ok (by cases hx <;> scalar)
  case Ocast16signed => un args hx => ok (by cases hx <;> scalar)
  case Oadd => bin args hx hy => ok (add_inj hx hy)
  case Oaddshift => bin args hx hy => ok (add_inj hx (shift_inj _ hy))
  case Oaddimm => un args hx => ok (add_inj hx (.int _))
  case Osub => bin args hx hy => ok (sub_inj hx hy)
  case Osubshift => bin args hx hy => ok (sub_inj hx (shift_inj _ hy))
  case Orsubshift => bin args hx hy => ok (sub_inj (shift_inj _ hy) hx)
  case Orsubimm => un args hx => ok (sub_inj (.int _) hx)
  case Omul => bin args hx hy => ok (mul_inj hx hy)
  case Omla =>
    rcases args with _|⟨hx,_|⟨hy,_|⟨hz,_|_⟩⟩⟩ <;> first
      | exact no | exact ok (add_inj (mul_inj hx hy) hz)
  case Omulhs => bin args hx hy => ok (mulhs_inj hx hy)
  case Omulhu => bin args hx hy => ok (mulhu_inj hx hy)
  case Odiv => bin args hx hy => (by cases hx <;> cases hy <;> partialop divs)
  case Odivu => bin args hx hy => (by cases hx <;> cases hy <;> partialop divu)
  case Oand => bin args hx hy => ok (and_inj hx hy)
  case Oandshift => bin args hx hy => ok (and_inj hx (shift_inj _ hy))
  case Oandimm => un args hx => ok (and_inj hx (.int _))
  case Oor => bin args hx hy => ok (or_inj hx hy)
  case Oorshift => bin args hx hy => ok (or_inj hx (shift_inj _ hy))
  case Oorimm => un args hx => ok (or_inj hx (.int _))
  case Oxor => bin args hx hy => ok (xor_inj hx hy)
  case Oxorshift => bin args hx hy => ok (xor_inj hx (shift_inj _ hy))
  case Oxorimm => un args hx => ok (xor_inj hx (.int _))
  case Obic => bin args hx hy => ok (and_inj hx (notint_inj hy))
  case Obicshift => bin args hx hy => ok (and_inj hx (notint_inj (shift_inj _ hy)))
  case Onot => un args hx => ok (notint_inj hx)
  case Onotshift => un args hx => ok (notint_inj (shift_inj _ hx))
  case Oshl => bin args hx hy => ok (shl_inj hx hy)
  case Oshr => bin args hx hy => ok (shr_inj hx hy)
  case Oshru => bin args hx hy => ok (shru_inj hx hy)
  case Oshift => un args hx => ok (shift_inj _ hx)
  case Oshrximm => un args hx => (by cases hx <;> partialop shrx)
  case Onegf => un args hx => ok (by cases hx <;> scalar)
  case Oabsf => un args hx => ok (by cases hx <;> scalar)
  case Oaddf => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Osubf => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Omulf => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Odivf => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Onegfs => un args hx => ok (by cases hx <;> scalar)
  case Oabsfs => un args hx => ok (by cases hx <;> scalar)
  case Oaddfs => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Osubfs => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Omulfs => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Odivfs => bin args hx hy => ok (by cases hx <;> cases hy <;> scalar)
  case Osingleoffloat => un args hx => ok (by cases hx <;> scalar)
  case Ofloatofsingle => un args hx => ok (by cases hx <;> scalar)
  case Ointoffloat => un args hx => (by cases hx <;> first | exact no | exact map_ok _ fun _ => .int _)
  case Ointuoffloat => un args hx => (by cases hx <;> first | exact no | exact map_ok _ fun _ => .int _)
  case Ofloatofint => un args hx => (by cases hx <;> first | exact no | exact ok (.float _))
  case Ofloatofintu => un args hx => (by cases hx <;> first | exact no | exact ok (.float _))
  case Ointofsingle => un args hx => (by cases hx <;> first | exact no | exact map_ok _ fun _ => .int _)
  case Ointuofsingle => un args hx => (by cases hx <;> first | exact no | exact map_ok _ fun _ => .int _)
  case Osingleofint => un args hx => (by cases hx <;> first | exact no | exact ok (.single _))
  case Osingleofintu => un args hx => (by cases hx <;> first | exact no | exact ok (.single _))
  case Omakelong => bin args hx hy => ok (hx.longofwords hy)
  case Olowlong => un args hx => ok hx.loword
  case Ohighlong => un args hx => ok hx.hiword
  case Ocmp c => exact ok (optbool_inj (cond c args))
  case Osel c t =>
    rcases args with _|⟨hx,_|⟨hy,tl⟩⟩ <;> first
      | exact no | exact ok (select_inj t (cond c tl) hx hy)

theorem symbol_address_inject {ge : Symbols}
    (sym : ∀ id b, ge id = some b → j b = some (b, 0)) (s : Ident) (o : Ptrofs) :
    Val.inject j (symbol_address ge s o) (symbol_address ge s o) := by
  unfold symbol_address
  split
  · next b e => exact .ptr _ _ _ _ _ (sym _ _ e) (by simp [I32.add, I32.repr])
  · exact .undef _

theorem eval_operation_inject {ge : Symbols} {sp sp' v : Val} {op : Operation}
    (sym : ∀ id b, ge id = some b → j b = some (b, 0)) (mem : Inject j m tm)
    (stack : Val.inject j sp sp') (args : Val.inject_list j xs ys)
    (ev : eval_operation cfg ge sp op xs (Mem.valid_pointer m) = some v) :
    ∃ w, eval_operation cfg ge sp' op ys (Mem.valid_pointer tm) = some w ∧ Val.inject j v w :=
  eval_operation_inject_of (fun s o _ => symbol_address_inject sym s o) mem.cmpu_bool stack args ev

theorem eval_builtin_arg_inject {A : Type} {ge : Symbols} {rs rs' : A → Val} {sp sp' v : Val}
    {a : BuiltinArg A} (sym : ∀ id b, ge id = some b → j b = some (b, 0)) (mem : Inject j m tm)
    (stack : Val.inject j sp sp') (regs : ∀ r ∈ params_of_builtin_arg a, Val.inject j (rs r) (rs' r))
    (ev : eval_builtin_arg cfg ge rs sp m a = some v) :
    ∃ w, eval_builtin_arg cfg ge rs' sp' tm a = some w ∧ Val.inject j v w := by
  have glob := symbol_address_inject sym
  induction a generalizing v <;> simp only [eval_builtin_arg] at ev ⊢
  case BA r => cases ev; exact ⟨_, rfl, regs r (by simp [params_of_builtin_arg])⟩
  case BA_int => cases ev; exact ⟨_, rfl, .int _⟩
  case BA_long => cases ev; exact ⟨_, rfl, .long _⟩
  case BA_float => cases ev; exact ⟨_, rfl, .float _⟩
  case BA_single => cases ev; exact ⟨_, rfl, .single _⟩
  case BA_loadstack => exact mem.loadv ev (stack.offset _)
  case BA_addrstack => cases ev; exact ⟨_, rfl, stack.offset _⟩
  case BA_loadglobal => exact mem.loadv ev (glob _ _)
  case BA_addrglobal => cases ev; exact ⟨_, rfl, glob _ _⟩
  case BA_splitlong hi lo ihh ihl =>
    obtain ⟨a, ha, ev⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨b, hb, ev⟩ := Option.bind_eq_some_iff.mp ev
    cases ev
    obtain ⟨a', ea, ia⟩ := ihh (fun r h => regs r (by simp [params_of_builtin_arg, h])) ha
    obtain ⟨b', eb, ib⟩ := ihl (fun r h => regs r (by simp [params_of_builtin_arg, h])) hb
    exact ⟨_, by rw [ea, eb]; rfl, ia.longofwords ib⟩
  case BA_addptr hi lo ihh ihl =>
    obtain ⟨a, ha, ev⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨b, hb, ev⟩ := Option.bind_eq_some_iff.mp ev
    cases ev
    obtain ⟨a', ea, ia⟩ := ihh (fun r h => regs r (by simp [params_of_builtin_arg, h])) ha
    obtain ⟨b', eb, ib⟩ := ihl (fun r h => regs r (by simp [params_of_builtin_arg, h])) hb
    exact ⟨_, by rw [ea, eb]; rfl, add_inj ia ib⟩

end LCC.ARM
