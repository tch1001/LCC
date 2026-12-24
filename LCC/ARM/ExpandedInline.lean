/- Builtins in expanded code. -/
import LCC.ARM.ExpandedCopy
import LCC.ARM.ExternalProof

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg Ireg Asmgen Instruction ShiftOp

variable [Offsets] [Caller] {cfg : Config} {te xe : Genv Asm.Fundef} {fb : Block} {f xf : Function} {rs rs' : Regset}
  {m m' tm : Mem} {c k x : Code} {i : Instruction} {n j : Nat} {ext : ExternalCall} {v v' w : Val}
  {vs ws : List Val} {tr : Trace} {ef : ExternalFunction} {args : List Arg} {res : Result}

/-! ## Results -/

theorem Meets.refl (rs : Regset) : Meets rs rs := fun _ _ _ => .inr rfl

theorem Meets.set (h : Meets rs rs') (p : Preg) (l : Lessdef v v') : Meets (Asm.set rs p v) (Asm.set rs' p v') := by
  intro q ok ne
  by_cases e : q = p
  · subst e; rw [set_same,set_same]; exact l
  · rw [set_other _ _ _ _ e,set_other _ _ _ _ e]; exact h q ok ne

theorem Meets.set_res (h : Meets rs rs') (res : Result) (l : Lessdef v v') :
    Meets (Asm.set_res res v rs) (Asm.set_res res v' rs') := by
  induction res generalizing rs rs' v v' with
  | BR p => exact h.set p l
  | BR_none => exact h
  | BR_splitlong _ _ ih₁ ih₂ => exact ih₂ (ih₁ h l.hi) l.lo

/-- No result. -/
theorem Meets.none (h : Meets rs rs') (res : Result) : Meets (Asm.set_res res Vundef rs) rs' := by
  induction res generalizing rs with
  | BR p =>
    intro q ok ne
    by_cases e : q = p
    · subst e; exact .inl (set_same ..)
    · rw [Asm.set_res,set_other _ _ _ _ e]; exact h q ok ne
  | BR_none => exact h
  | BR_splitlong _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

theorem undef_member {p : Preg} {xs : List Preg} (h : p ∈ xs ∨ rs p = Vundef) : Asm.undef_regs xs rs p = Vundef := by
  induction xs generalizing rs with
  | nil => exact h.resolve_left (by simp)
  | cons x xs ih =>
    refine ih ?_
    by_cases e : p = x
    · subst e; exact .inr (set_same ..)
    · rw [set_other _ _ _ _ e]
      exact h.imp (fun m => (List.mem_cons.mp m).resolve_left e) id

theorem meets_undef {xs : List Preg} (h : ∀ q, if_preg q = true → q ≠ IR IR14 → q ∉ xs → rs' q = rs q) :
    Meets (Asm.undef_regs xs rs) rs' := by
  intro q ok ne
  by_cases e : q ∈ xs
  · exact .inl (undef_member (.inl e))
  · rw [undef_preserve e]; exact .inr (h q ok ne e).symm

/-- The registers after a builtin that destroys `xs`. -/
def after (ef : ExternalFunction) (res : Result) (v : Val) (rs : Regset) : Regset :=
  Asm.set_res res v (Asm.undef_regs (IR IR14 :: (destroyed_by_builtin ef).map preg_of) rs)

theorem set_res_keep {p : Preg} (h : DataRes res) (hp : p = PC ∨ p = IR IR13) :
    Asm.set_res res v rs p = rs p := by
  induction res generalizing rs v with
  | BR q => exact set_other _ _ _ _ (by rintro rfl; exact hp.elim h.1 h.2.1)
  | BR_none => rfl
  | BR_splitlong _ _ ih₁ ih₂ => rw [Asm.set_res,ih₂ h.2,ih₁ h.1]

theorem after_pc (h : DataRes res) : after ef res v rs PC = rs PC := by
  rw [after,set_res_keep h (.inl rfl),undef_preserve]
  simp only [List.mem_cons,not_or]
  exact ⟨by decide,fun h => by
    obtain ⟨r,_,eq⟩ := List.mem_map.mp h
    exact (preg_of_data r).1 eq⟩

/-! ## Runs with at most one event -/

/-- A silent run, or a run with one step that can have an event. -/
def Acts (cfg : Config) (xe : Genv Asm.Fundef) (ext : ExternalCall) (tr : Trace) (s t : State) : Prop :=
  (tr = [] ∧ ∃ j, Runs cfg xe j s t) ∨
    ∃ i j s' t', Runs cfg xe i s s' ∧ Expanded.Step cfg xe ext s' tr t' ∧ Runs cfg xe j t' t

theorem Seg.acts (h : Seg cfg xe j rs m rs' m') (odd : Freg → Val) :
    ∃ odd', Acts cfg xe ext [] ⟨⟨rs,odd⟩,m⟩ ⟨⟨rs',odd'⟩,m'⟩ := by
  obtain ⟨odd',h⟩ := h odd
  exact ⟨odd',.inl ⟨rfl,_,h⟩⟩

theorem Acts.after {s mid t : State} (h : Acts cfg xe ext tr mid t) (run : Runs cfg xe j s mid) :
    Acts cfg xe ext tr s t := by
  rcases h with ⟨rfl,i,h⟩|⟨i,l,_,_,h,st,g⟩
  · exact .inl ⟨rfl,_,run.trans h⟩
  · exact .inr ⟨_,_,_,_,run.trans h,st,g⟩

theorem Acts.before {s mid t : State} (h : Acts cfg xe ext tr s mid) (run : Runs cfg xe j mid t) :
    Acts cfg xe ext tr s t := by
  rcases h with ⟨rfl,i,h⟩|⟨i,l,_,_,h,st,g⟩
  · exact .inl ⟨rfl,_,h.trans run⟩
  · exact .inr ⟨_,_,_,_,h,st,g.trans run⟩

/-- A builtin that stays. -/
theorem At.kept (H : Here cfg te xe fb f xf) (a : At xf fb n rs (Pbuiltin ef args res :: k))
    (hk : kept ef = true) (ev : args.mapM (eval_builtin_arg cfg xe.symbols rs (rs (IR IR13)) m) = some vs)
    (call : ext ef xe.toSenv vs m tr v m') (dr : DataRes res) :
    (∀ odd, Expanded.Step cfg xe ext ⟨⟨rs,odd⟩,m⟩ tr ⟨.of (nextinstr_nf (after ef res v rs)),m'⟩) ∧
      At xf fb (n+1) (nextinstr_nf (after ef res v rs)) k :=
  ⟨fun odd => .builtin (r := ⟨rs,odd⟩) (at_code H a.pc a.le a.code).fetch_head hk ev call,
    a.next (by rw [nextinstr_nf,nextinstr,set_same]; exact congrArg (Val.offset_ptr · 1) (after_pc dr))⟩

/-! ## Addresses of volatile accesses -/

theorem data_eval {e : Arg} {g : Symbols} (d : DataArg e) (o : Only IR14 rs rs') :
    eval_builtin_arg cfg g rs' (rs' (IR IR13)) m e = eval_builtin_arg cfg g rs (rs (IR IR13)) m e := by
  have sp : rs' (IR IR13) = rs (IR IR13) := o _ rfl (by simp)
  rw [sp]
  induction e <;> simp only [eval_builtin_arg]
  case BA p =>
    rw [o p]
    · cases p
      · rfl
      · rfl
      · exact (d.2.2.2 _ rfl).elim
      · exact (d.1 rfl).elim
    · exact d.2.2.1
  case BA_splitlong a b ha hb => rw [ha d.1,hb d.2]
  case BA_addptr a b ha hb => rw [ha d.1,hb d.2]

private theorem access_eval {b : Ireg} {o : Int32} {g : Symbols} :
    ∃ w, eval_builtin_arg cfg g rs (rs (IR IR13)) m (Inline.access b o) = some w ∧
      Lessdef (Val.add (rs (IR b)) (Vint o)) w := by
  unfold Inline.access
  split
  next h =>
    subst h
    refine ⟨_,rfl,?_⟩
    cases rs (IR b) <;> first | (exact .inl rfl) | (exact .inr (congrArg _ (BitVec.add_zero _)))
  next => exact ⟨_,rfl,.inr rfl⟩

theorem address_run (H : Here cfg te xe fb f xf) {ch : MemoryChunk} {e : Arg} {b : Ireg} {o : Int32}
    (h : memAddress cfg ch e = .ok (x,b,o)) (d : DataArg e)
    (ev : eval_builtin_arg cfg xe.symbols rs (rs (IR IR13)) m e = some v) (a : At xf fb n rs (x ++ k)) :
    ∃ rs' w, Seg cfg xe x.length rs m rs' m ∧ At xf fb (n + x.length) rs' k ∧ Only IR14 rs rs' ∧
      eval_builtin_arg cfg xe.symbols rs' (rs' (IR IR13)) m (Inline.access b o) = some w ∧ Lessdef v w := by
  have offset : ∀ {r : Ireg} {ofs : Int32}, r ≠ IR14 → Lessdef v (Val.add (rs (IR r)) (Vint ofs)) →
      (if offsetInRange cfg ch ofs then ([],r,ofs) else (addImmediate cfg IR14 r ofs,IR14,0)) = (x,b,o) →
      ∃ rs' w, Seg cfg xe x.length rs m rs' m ∧ At xf fb (n + x.length) rs' k ∧ Only IR14 rs rs' ∧
        eval_builtin_arg cfg xe.symbols rs' (rs' (IR IR13)) m (Inline.access b o) = some w ∧ Lessdef v w := by
    intro r ofs ne l h
    split at h <;> cases h
    · obtain ⟨w,e,l'⟩ := access_eval (cfg := cfg) (m := m) (rs := rs) (b := b) (o := o) (g := xe.symbols)
      exact ⟨rs,w,.refl _ _,a,fun _ _ _ => rfl,e,l.trans l'⟩
    · obtain ⟨rs₁,s,a₁,val,keep⟩ := immediate_run H ne.symm m a
      exact ⟨rs₁,_,s,a₁,keep,rfl,by rw [val]; exact l⟩
  unfold memAddress at h
  dsimp only at h
  split at h
  · cases h
    cases ev
    exact ⟨rs,_,.refl _ _,a,fun _ _ _ => rfl,rfl,.inr rfl⟩
  · cases ev
    refine offset (by decide) ?_ (Res.ok.inj h)
    cases rs (IR IR13) <;> first | (exact .inl rfl) | exact .inr rfl
  · next id ofs =>
    cases h
    cases ev
    have e' : exec_instr cfg xe.symbols xf (Ploadsymbol IR14 id ofs) rs m =
      some ⟨nextinstr (set rs (IR IR14) (symbol_address xe.symbols id ofs)),m⟩ := rfl
    obtain ⟨s,b⟩ := a.plain H rfl e' rfl
    refine ⟨_,_,s,b,fun q ok ne => ?_,rfl,.inr (by simp)⟩
    cases q <;> first | (cases ok; done) | (simp only [next_ir,next_fr]; exact set_other _ _ _ _ ne)
  · cases ev
    exact offset (not_ra d.1) (.inr rfl) (Res.ok.inj h)
  · cases h

/-! ## Every builtin -/

/-- What the code of a builtin does with the values `ws` or more defined
    ones: it has the effect of the call. -/
def Effect (cfg : Config) (xe : Genv Asm.Fundef) (ext : ExternalCall) (xf : Function) (fb : Block) (n : Nat)
    (rs : Regset) (tm : Mem) (k : Code) (ef : ExternalFunction) (res : Result) (tr : Trace) (w : Val) (m' : Mem)
    (len : Nat) : Prop :=
  ∃ v rs' tm', Lessdef w v ∧ Extends m' tm' ∧ Meets (after ef res v rs) rs' ∧ At xf fb (n+len) rs' k ∧
    ∀ odd, ∃ odd', Acts cfg xe ext tr ⟨⟨rs,odd⟩,tm⟩ ⟨⟨rs',odd'⟩,tm'⟩

private theorem next_meets : Meets rs (nextinstr_nf rs) :=
  .of_eq fun q ok _ => by cases q <;> first | (cases ok; done) | rfl

private theorem after_only (h : Only IR14 rs rs') : Meets (after ef res v rs) (after ef res v rs') := by
  refine Meets.set_res ?_ res (.inr rfl)
  refine meets_undef fun q ok ne no => ?_
  rw [undef_preserve no]; exact h q ok ne

private theorem after_plain (e : destroyed_by_builtin ef = []) : Meets (after ef res v rs) (Asm.set_res res v rs) :=
  Meets.set_res (meets_undef fun _ _ _ _ => rfl) res (.inr rfl)

private theorem kept_effect (H : Here cfg te xe fb f xf) (compat : ExternalCompatible ext)
    (a : At xf fb n rs (Pbuiltin ef args res :: k)) (hk : kept ef = true) (dr : DataRes res)
    (ev : args.mapM (eval_builtin_arg cfg xe.symbols rs (rs (IR IR13)) tm) = some vs)
    (call : ext ef xe.toSenv ws m tr w m') (ld : ListForall2 Lessdef ws vs) (mem : Extends m tm) :
    Effect cfg xe ext xf fb n rs tm k ef res tr w m' 1 := by
  obtain ⟨v,tm',tc,lv,mem'⟩ := compat _ _ _ _ _ _ _ _ _ call ld mem
  obtain ⟨st,b⟩ := a.kept H hk ev tc dr
  exact ⟨v,_,tm',lv,mem',next_meets,b,fun odd => ⟨_,.inr ⟨0,0,_,_,.refl _,st odd,.refl _⟩⟩⟩

private theorem lessdef_trans {xs ys zs : List Val} (h : ListForall2 Lessdef xs ys)
    (g : ListForall2 Lessdef ys zs) : ListForall2 Lessdef xs zs := by
  induction h generalizing zs with
  | nil => exact g
  | cons a _ ih => cases g with | cons b g => exact .cons (a.trans b) (ih g)

private theorem annot_effect (H : Here cfg te xe fb f xf) (known : Events.Known cfg ext) {kind text : _} {ty : Typ}
    {p q : Preg} {i : Instruction} (dp : Data p) (hp : if_preg p = true)
    (a : At xf fb n rs (Pbuiltin (.EF_annot kind text [ty]) [.BA p] .BR_none :: (if p = q then [] else [i]) ++ k))
    (move : ∀ r n, At xf fb n r (i :: k) → ∃ r', Seg cfg xe 1 r tm r' tm ∧ At xf fb (n+1) r' k ∧
      ∀ s, if_preg s = true → r' s = Asm.set r q (r p) s)
    (call : ext (.EF_annot_val kind text ty) xe.toSenv [rs p] tm tr w m') (l : Lessdef v w) {m₀ : Mem}
    (mem : Extends m₀ m') :
    Effect cfg xe ext xf fb n rs tm k (.EF_annot_val kind text ty) (.BR q) tr v m₀
      (Pbuiltin (.EF_annot kind text [ty]) [.BA p] .BR_none :: if p = q then [] else [i]).length := by
  rw [known.annotVal] at call
  cases call with
  | @intro _ _ _ shownEv shown =>
  have call' : ext (.EF_annot kind text [ty]) xe.toSenv [rs p] m' [.Event_annot text [shownEv]] Vundef m' := by
    rw [known.annot]; exact .intro (.cons shown .nil)
  obtain ⟨st,b⟩ := a.kept H rfl (vs := [rs p]) rfl call' trivial
  generalize hr : nextinstr_nf (after (.EF_annot kind text [ty]) .BR_none Vundef rs) = r₁ at st b
  have same : ∀ s, if_preg s = true → s ≠ IR IR14 → r₁ s = rs s := by
    intro s ok ne
    subst hr
    cases s <;> first | (cases ok; done) | exact set_other rs (IR IR14) Vundef _ ne
  have base : ∀ r', (∀ s, if_preg s = true → s ≠ IR IR14 → r' s = Asm.set rs q (rs p) s) →
      Meets (after (.EF_annot_val kind text ty) (.BR q) (rs p) rs) r' := by
    intro r' h s ok ne
    refine .inr ?_
    rw [h s ok ne]
    change Asm.set _ q _ s = _
    by_cases e : s = q
    · subst e; rw [set_same,set_same]
    · rw [set_other _ _ _ _ e,set_other _ _ _ _ e]; exact set_other _ _ _ _ ne
  by_cases e : p = q
  · subst e
    rw [if_pos rfl] at b ⊢
    refine ⟨_,r₁,_,l,mem,base r₁ fun s ok ne => ?_,b,fun odd => ⟨_,.inr ⟨0,0,_,_,.refl _,st odd,.refl _⟩⟩⟩
    rw [same s ok ne]
    by_cases e : s = p
    · subst e; rw [set_same]
    · rw [set_other _ _ _ _ e]
  · rw [if_neg e] at b ⊢
    obtain ⟨r₂,s,c,eq⟩ := move _ _ b
    refine ⟨_,r₂,_,l,mem,base r₂ fun s ok ne => ?_,c,fun odd => ?_⟩
    · rw [eq s ok]
      by_cases e : s = q
      · subst e; rw [set_same,set_same]; exact same p hp dp.2.2.1
      · rw [set_other _ _ _ _ e,set_other _ _ _ _ e]; exact same s ok ne
    · obtain ⟨odd',s⟩ := s fun _ => Vundef
      exact ⟨odd',.inr ⟨0,1,_,_,.refl _,st odd,s⟩⟩

theorem inline_run (H : Here cfg te xe fb f xf) (known : Events.Known cfg ext) (compat : ExternalCompatible ext)
    {lbl : Pos} (h : Inline.inline cfg lbl ef args res = .ok x)
    (ev : args.mapM (eval_builtin_arg cfg xe.symbols rs (rs (IR IR13)) tm) = some vs)
    (call : ext ef xe.toSenv ws m tr w m') (ld : ListForall2 Lessdef ws vs) (mem : Extends m tm)
    (da : ∀ a ∈ args, DataArg a) (dr : DataRes res)
    (lab : ∀ u w, x = u ++ Plabel lbl :: w → Plabel lbl ∉ u →
      label_pos lbl 0 xf.fn_code = some (n + u.length + 1))
    (a : At xf fb n rs (x ++ k)) :
    Effect cfg xe ext xf fb n rs tm k ef res tr w m' x.length := by
  unfold Inline.inline at h
  split at h
  · cases h; exact kept_effect H compat a rfl dr ev call ld mem
  · cases h; exact kept_effect H compat a rfl dr ev call ld mem
  · cases h; exact kept_effect H compat a rfl dr ev call ld mem
  · split at h
    · next b hb =>
      split at h <;> try contradiction
      next ha =>
      cases h
      obtain ⟨v,tm',tc,lv,mem'⟩ := compat _ _ _ _ _ _ _ _ _ call ld mem
      rw [known.builtin hb] at tc
      cases tc with
      | intro fn =>
      obtain ⟨rs',s,b,meets⟩ := arith_run H ha _ _ _ _ da dr ev fn a
      exact ⟨v,rs',tm,lv,mem',(after_plain rfl).trans meets,b,fun odd => s.acts odd⟩
    · next name sg _ _ =>
      obtain ⟨_,hc,h⟩ := Res.bind_inversion h
      cases h
      have named : external name = true := by
        unfold Inline.externalCode at hc
        split at hc
        · assumption
        · cases hc
      obtain ⟨v,rs₁,tm',lv,mem',meets,b,acts⟩ := kept_effect H compat a named dr ev call ld mem
      obtain ⟨s,c⟩ := b.plain H rfl (m' := tm') (rs' := nextinstr rs₁) rfl rfl
      refine ⟨v,_,tm',lv,mem',meets.trans (.of_eq fun q ok _ => by cases q <;> first | (cases ok; done) | rfl),c,
        fun odd => ?_⟩
      obtain ⟨odd₁,acts⟩ := acts odd
      obtain ⟨odd₂,s⟩ := s odd₁
      exact ⟨odd₂,acts.before s⟩
  · next addr =>
    obtain ⟨⟨p,base,o⟩,hp,h⟩ := Res.bind_inversion h
    cases h
    obtain ⟨v₁,ev₁,rfl⟩ := mapM_one ev
    rw [List.append_assoc] at a
    obtain ⟨rs₁,w₁,s,b,only,ew,l₁⟩ := address_run H hp (da _ (by simp)) ev₁ a
    obtain ⟨v,rs',tm',lv,mem',meets,c,acts⟩ := kept_effect H compat b rfl dr (vs := [w₁])
      (by simp only [List.mapM_cons,ew,List.mapM_nil]; rfl) call (lessdef_trans ld (.cons l₁ .nil)) mem
    refine ⟨v,rs',tm',lv,mem',(after_only only).trans meets,?_,fun odd => ?_⟩
    · rw [List.length_append,← Nat.add_assoc]; exact c
    · obtain ⟨odd₁,s⟩ := s odd
      obtain ⟨odd₂,acts⟩ := acts odd₁
      exact ⟨odd₂,acts.after s⟩
  · next addr src =>
    obtain ⟨⟨p,base,o⟩,hp,h⟩ := Res.bind_inversion h
    cases h
    obtain ⟨v₁,v₂,ev₁,ev₂,rfl⟩ := mapM_two ev
    rw [List.append_assoc] at a
    obtain ⟨rs₁,w₁,s,b,only,ew,l₁⟩ := address_run H hp (da _ (by simp)) ev₁ a
    obtain ⟨v,rs',tm',lv,mem',meets,c,acts⟩ := kept_effect H compat b rfl dr (vs := [w₁,v₂])
      (by rw [← data_eval (da src (by simp)) only] at ev₂; simp only [List.mapM_cons,ew,ev₂,List.mapM_nil]; rfl) call
      (lessdef_trans ld (.cons l₁ (.cons (.inr rfl) .nil))) mem
    refine ⟨v,rs',tm',lv,mem',(after_only only).trans meets,?_,fun odd => ?_⟩
    · rw [List.length_append,← Nat.add_assoc]; exact c
    · obtain ⟨odd₁,s⟩ := s odd
      obtain ⟨odd₂,acts⟩ := acts odd₁
      exact ⟨odd₂,acts.after s⟩
  · next sz al dst src =>
    obtain ⟨v,tm',tc,lv,mem'⟩ := compat _ _ _ _ _ _ _ _ _ call ld mem
    rw [known.memcpy] at tc
    obtain ⟨rfl,rfl,j,rs',m₁,s,b,same,keep⟩ := memcpy_run H h ev tc (da _ (by simp)) (da _ (by simp)) lab a
    refine ⟨Vundef,rs',m₁,lv,same _ mem',Meets.none (meets_undef fun q ok ne no => keep q ?_) res,b,fun odd => s.acts odd⟩
    simp only [destroyed_by_builtin,List.map,preg_of,List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    exact ⟨ok,no.2.1,no.2.2.1,no.2.2.2.1,no.1,no.2.2.2.2⟩
  · next kind text ty arg =>
    obtain ⟨v,tm',tc,lv,mem'⟩ := compat _ _ _ _ _ _ _ _ _ call ld mem
    dsimp only at h
    split at h
    · next p q =>
      obtain ⟨_,hv,rfl⟩ := mapM_one ev
      cases hv
      have d := da _ (List.mem_singleton_self _)
      have e : (if p = q then [] else [Pmov q (SOreg p)]) = if IR p = IR q then [] else [Pmov q (SOreg p)] := by
        simp
      rw [e] at h
      cases h
      refine annot_effect H known d rfl a (fun r n b => ?_) tc lv mem'
      have e' : exec_instr cfg xe.symbols xf (Pmov q (SOreg p)) r tm =
        some ⟨nextinstr_nf (set r (IR q) (r (IR p))),tm⟩ := rfl
      obtain ⟨s,c⟩ := b.plain H rfl e' rfl
      exact ⟨_,s,c,fun t ok => by cases t <;> first | (cases ok; done) | rfl⟩
    · next p q =>
      obtain ⟨_,hv,rfl⟩ := mapM_one ev
      cases hv
      have d := da _ (List.mem_singleton_self _)
      have e : (if p = q then [] else [Pfcpyd q p]) = if FR p = FR q then [] else [Pfcpyd q p] := by
        simp
      rw [e] at h
      cases h
      refine annot_effect H known d rfl a (fun r n b => ?_) tc lv mem'
      have e' : exec_instr cfg xe.symbols xf (Pfcpyd q p) r tm =
        some ⟨nextinstr (set r (FR q) (r (FR p))),tm⟩ := rfl
      obtain ⟨s,c⟩ := b.plain H rfl e' rfl
      exact ⟨_,s,c,fun t ok => by cases t <;> first | (cases ok; done) | rfl⟩
    · cases h
  · cases h

end LCC.ARM.Expanded
