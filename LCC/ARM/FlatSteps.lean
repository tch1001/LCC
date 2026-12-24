/- Each step of flat Mach in expanded code. -/
import LCC.ARM.FlatPaths

namespace LCC.ARM.Flat
open Asm Asmexpand Preg Asmgen Expanded

/-- The two assembly programs of a Mach program. -/
structure Env (cfg : Config) (ge : Mach.genv) (te xe : Genv Asm.Fundef) : Prop where
  first : Asmgen.EnvMatch cfg ge te
  built : ∀ {fb f}, ge.find_funct_ptr fb = some (.Internal f) → f.fn_sig.sig_cc.cc_vararg = none →
    ∃ tf xf, Built cfg ge te xe fb f tf xf
  external : ∀ {fb ef}, ge.find_funct_ptr fb = some (.External ef) → xe.find_funct_ptr fb = some (.External ef)
  symbols : xe.symbols = te.symbols
  senv : xe.toSenv = ge.toSenv

/-! ## Return addresses -/

/-- The place after the call and before the copies for its result. -/
def returnPlace (cfg : Config) (f : Mach.Function) (c : Mach.Code) : Nat :=
  match transf_function cfg f, transl_code cfg f c false with
  | .ok tf, .ok k =>
    let n := tf.fn_code.length - k.length
    place cfg tf n - match tf.fn_code[n-1]? with
      | some (.Pblsymb _ s) | some (.Pblreg _ s) => (fixup_result cfg .incoming s).length
      | _ => 0
  | _, _ => 0

def returns [Offsets] (cfg : Config) (f : Mach.Function) (c : Mach.Code) (ofs : Ptrofs) : Prop :=
  ofs = match (transf_function cfg f).bind (lower_function cfg) with
    | .ok xf => Offsets.saved xf.fn_code (returnPlace cfg f c)
    | .error _ => 0

variable [Offsets] [Caller] {cfg : Config} {ge : Mach.genv} {te xe : Genv Asm.Fundef} {ext : ExternalCall}
  {fb : Block} {sp : Val} {rs : Mach.regset} {r : Regs} {m m' tm : Mem}
  {c : Mach.Code} {k : Asm.Code} {n : Nat} {f : Mach.Function} {tf xf : Asm.Function} {s : Stack}
  {sg : Signature} {ros : Sum Mreg Ident} {f' : Block} {ofs : Ptrofs}

private theorem drop_get {i : Asm.Instruction} {l : Asm.Code} (h : l.drop n = i :: k) :
    n < l.length ∧ l[n]? = some i ∧ k.length = l.length - (n+1) ∧ l.drop (n+1) = k := by
  have lt : n < l.length := by
    have := congrArg List.length h
    simp at this; omega
  have d : l.drop (n+1) = k := by rw [← List.drop_drop,h]; rfl
  refine ⟨lt,?_,by rw [← d,List.length_drop],d⟩
  rw [List.drop_eq_getElem_cons lt] at h
  rw [List.getElem?_eq_getElem lt,(List.cons.inj h).1]

private theorem call_place {i : Asm.Instruction} (tr : transf_function cfg f = .ok tf)
    (cont : transl_code cfg f c false = .ok k) (hd : tf.fn_code.drop n = i :: k)
    (hi : (∃ id, i = .Pblsymb id sg) ∨ ∃ a, i = .Pblreg a sg) :
    returnPlace cfg f c = place cfg tf (n+1) - (fixup_result cfg .incoming sg).length := by
  obtain ⟨lt,get,len,_⟩ := drop_get hd
  have e : tf.fn_code.length - k.length = n+1 := by omega
  simp only [returnPlace,tr,cont,e,Nat.add_sub_cancel,get]
  rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

private theorem float_reg {q : Mreg} {i : Ireg} (h : ireg_of q = .ok i) : is_float_reg q = false := by
  cases q <;> first | rfl | cases h

private theorem moves_ir {dir : Direction} {xs : List Copy} (ho : Ordered xs) (r : Regs) {i : Ireg}
    (hi : ∀ j, j < 4 → i ≠ coreReg j) : (moves (emitCopies dir xs) r).rs (IR i) = r.rs (IR i) :=
  moves_rest ho dir r (fun j h e => hi j h (Preg.IR.inj e)) nofun

private theorem not_core {i : Ireg} (h : i = .IR13 ∨ i = .IR14) (j : Nat) (_ : j < 4) : i ≠ coreReg j := by
  unfold coreReg
  rcases h with rfl|rfl <;> split <;> nofun

/-- The address of the callee after the copies. -/
theorem callee_address (env : Env cfg ge te xe) (ag : Agree rs sp r.rs)
    (addr : Mach.find_function_ptr ge ros rs = some f') (free : clear sg cfg ros) (v : Val) :
    (∀ id, ros = .inr id → symbol_address xe.symbols id 0 = Vptr f' 0) ∧
    (∀ q i, ros = .inl q → ireg_of q = .ok i →
      at_ (moves (fixup_arguments cfg .outgoing sg) r).rs v (IR i) = Vptr f' 0) := by
  constructor
  · rintro id rfl
    rw [env.symbols]
    exact find_symbol env.first addr
  · rintro q i rfl hi
    rw [at_ir,← ireg_of_ok hi]
    exact (moves_clear (argument_ordered cfg sg) r free (float_reg hi)).trans
      (ireg_of_ok hi ▸ find_register ag addr hi)

theorem call_step (env : Env cfg ge te xe)
    (hm : MatchX cfg ge te xe (.State s fb sp (.Mcall sg ros :: c) rs m) ⟨r,tm⟩)
    (addr : Mach.find_function_ptr ge ros rs = some f')
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (sig : ∀ fd, ge.find_funct_ptr f' = some fd → Mach.funsig fd = sg)
    (free : clear sg cfg ros) (back : returns cfg f c ofs) :
    ∃ j t, 0 < j ∧ Runs cfg xe j ⟨r,tm⟩ t ∧
      MatchX cfg ge te xe (.Call (.frame fb sp (.Vptr fb ofs) sg c s) f' rs m) t := by
  cases hm with
  | @state _ _ _ _ _ _ g tf xf ep n _ _ _ stack built under site pc ag _ mem =>
  have e := built.find
  rw [find] at e; cases e
  obtain ⟨body,le,hc⟩ := site
  rw [transl_code] at body
  obtain ⟨k,cont,e⟩ := Res.bind_inversion body
  change transl_code cfg f c false = .ok k at cont
  have H := built.here
  generalize hv : Vptr fb (I32.repr ((place cfg tf n + (fixup_arguments cfg .outgoing sg).length : Nat) : Int)) = v
  obtain ⟨sym,reg⟩ := callee_address env ag addr free v
  have go : ∀ i, tf.fn_code.drop n = i :: k → ((∃ id, i = .Pblsymb id sg) ∨ ∃ a, i = .Pblreg a sg) →
      (exec_instr cfg xe.symbols xf i (at_ (moves (fixup_arguments cfg .outgoing sg) r).rs v) tm =
        some ⟨set (set (at_ (moves (fixup_arguments cfg .outgoing sg) r).rs v) (IR RA) (Val.offset_ptr v 1)) PC
          (Vptr f' 0),tm⟩) → ∃ j t, 0 < j ∧ Runs cfg xe j ⟨r,tm⟩ t ∧
      MatchX cfg ge te xe (.Call (.frame fb sp (.Vptr fb ofs) sg c s) f' rs m) t := by
    intro i hd hi e
    obtain ⟨a,ha,code,next⟩ := H.layout.head hd
    have ha' : a = fixup_arguments cfg .outgoing sg ++ [i] ++ fixup_result cfg .incoming sg := by
      rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩ <;> cases ha <;> rfl
    subst ha'
    simp only [List.append_assoc,List.cons_append,List.nil_append] at code
    subst hv
    obtain ⟨run,le₂,code₂⟩ := out_jump H (xs := argumentCopies cfg sg) pc (H.layout.bound hd)
      code (by rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl) e
    have yes : calls i = true := by rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
    have small := H.layout.small
    have le₃ : place cfg tf n + (emitCopies .outgoing (argumentCopies cfg sg)).length + 1 ≤ xf.fn_code.length := le₂
    rw [linked_call yes (by omega)] at run
    have at_call : xf.fn_code[place cfg tf n + (emitCopies .outgoing (argumentCopies cfg sg)).length]? = some i := by
      have := congrArg (fun l : Asm.Code => l[(emitCopies .outgoing (argumentCopies cfg sg)).length]?) code
      simp only [List.getElem?_drop] at this
      rw [this]
      change (emitCopies .outgoing (argumentCopies cfg sg) ++ i :: _)[_]? = _
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    have found := Offsets.found_saved at_call yes small
    have back : ofs = Offsets.saved xf.fn_code (returnPlace cfg f c) := by
      rw [returns,built.trans] at back
      change ofs = match lower_function cfg tf with | .ok xf => _ | .error _ => _ at back
      rwa [H.layout.expand] at back
    obtain ⟨lt,_,_,hd'⟩ := drop_get hd
    simp only [List.length_append,List.length_cons,List.length_nil] at next
    change _ + (fixup_arguments cfg .outgoing sg).length + 1 ≤ _ at le₂
    have place_eq : returnPlace cfg f c = place cfg tf n + (fixup_arguments cfg .outgoing sg).length + 1 := by
      rw [call_place built.trans cont hd hi]; omega
    have after : place cfg tf (n+1) = place cfg tf n + (fixup_arguments cfg .outgoing sg).length + 1 +
        (fixup_result cfg .incoming sg).length := by rw [next]; omega
    refine ⟨_,_,Nat.succ_pos _,run,.call (.frame (n := n+1) stack built under ⟨cont,lt,hd'⟩ (p := place cfg tf n +
      (fixup_arguments cfg .outgoing sg).length + 1) ?_ found le₂ code₂ after) (by dsimp only; exact set_same ..) ?_ ?_ ?_ mem⟩
    · rw [back,place_eq]
    · dsimp only
      rw [set_other _ _ _ _ (by nofun),set_same,Stack.ra,back,place_eq]; rfl
    · dsimp only
      rw [set_other _ _ _ _ (by nofun),set_other _ _ _ _ (by decide),at_ir]
      exact (moves_ir (argument_ordered cfg sg) r (not_core (.inl rfl))).trans ag.stack
    · intro fd hf
      have eq := sig fd hf
      rw [eq]
      have l : Lands (fixup_arguments cfg .incoming sg) (cross (argumentCopies cfg sg) rs)
          (moves (fixup_arguments cfg .outgoing sg) r) := cross_moves (argument_ordered cfg sg) ag.data
      refine l.same ⟨?_,rfl⟩ emit_reads
      intro p a b
      dsimp only
      rw [set_other _ _ _ _ b,set_other _ (IR RA) _ _ a,at_other b]
  cases ros with
  | inl q =>
    change (do return Asm.Instruction.Pblreg (← ireg_of q) sg :: k : Res Asm.Code) = _ at e
    obtain ⟨i,hi,he⟩ := Res.bind_inversion e
    cases he
    refine go _ hc (.inr ⟨_,rfl⟩) ?_
    rw [← reg q i rfl hi]; subst hv; rfl
  | inr id =>
    change Res.ok (Asm.Instruction.Pblsymb id sg :: k) = _ at e
    cases e
    refine go _ hc (.inl ⟨_,rfl⟩) ?_
    rw [← sym id rfl]; subst hv; rfl

/-! ## Exits -/

theorem tailcall_step (env : Env cfg ge te xe)
    (hm : MatchX cfg ge te xe (.State s fb sp (.Mtailcall sg ros :: c) rs m) ⟨r,tm⟩)
    (addr : Mach.find_function_ptr ge ros rs = some f')
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (sig : ∀ fd, ge.find_funct_ptr f' = some fd → Mach.funsig fd = sg)
    (free : clear sg cfg ros)
    (link : Mach.load_stack cfg m sp Tptr f.fn_link_ofs = some s.sp)
    (saved : Mach.load_stack cfg m sp Tptr f.fn_retaddr_ofs = some s.ra) :
    ∃ j t, 0 < j ∧ Runs cfg xe j ⟨r,tm⟩ t ∧ MatchX cfg ge te xe (.Call s f' rs m) t := by
  cases hm with
  | @state _ _ _ _ _ _ g tf xf ep n _ _ _ stack built under site pc ag _ mem =>
  have e := built.find
  rw [find] at e; cases e
  obtain ⟨body,le,hc⟩ := site
  rw [transl_code] at body
  obtain ⟨k,_,e⟩ := Res.bind_inversion body
  have H := built.here
  have go : ∀ i, tf.fn_code.drop n = loadind_int cfg SP f.fn_retaddr_ofs RA
        (.Pfreeframe f.fn_stacksize f.fn_link_ofs :: i :: k) →
      (∀ l, lower cfg tf.fn_sig l i = .ok (fixup_arguments cfg .outgoing sg ++ [i])) →
      leaves i = true → calls i = false →
      (∀ r₁ v, Agree rs s.sp r₁.rs →
        exec_instr cfg xe.symbols xf i (at_ (moves (fixup_arguments cfg .outgoing sg) r₁).rs v) tm =
        some ⟨set (at_ (moves (fixup_arguments cfg .outgoing sg) r₁).rs v) PC (Vptr f' 0),tm⟩) →
      ∃ j t, 0 < j ∧ Runs cfg xe j ⟨r,tm⟩ t ∧ MatchX cfg ge te xe (.Call s f' rs m) t := by
    intro i hd ha hi no e
    obtain ⟨j,r₁,n₁,run,le₁,hd₁,pc₁,ag₁,lr₁⟩ := leave stack built under pc le hd ag mem link saved
    obtain ⟨a,ha',code,_⟩ := H.layout.head hd₁
    rw [ha] at ha'; cases ha'
    simp only [List.append_assoc,List.cons_append,List.nil_append] at code
    obtain ⟨run',_,_⟩ := out_jump H (xs := argumentCopies cfg sg) pc₁ (H.layout.bound hd₁)
      code hi (e r₁ _ ag₁)
    rw [linked_function no] at run'
    refine ⟨_,_,Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ j),run.trans run',
      .call stack (by dsimp only; exact set_same ..) ?_ ?_ ?_ mem⟩
    · dsimp only
      rw [set_other _ _ _ _ (by nofun),at_ir]
      exact (moves_ir (argument_ordered cfg sg) r₁ (not_core (.inr rfl))).trans lr₁
    · dsimp only
      rw [set_other _ _ _ _ (by nofun),at_ir]
      exact (moves_ir (argument_ordered cfg sg) r₁ (not_core (.inl rfl))).trans ag₁.stack
    · intro fd hf
      rw [sig fd hf]
      have l : Lands (fixup_arguments cfg .incoming sg) (cross (argumentCopies cfg sg) rs)
          (moves (fixup_arguments cfg .outgoing sg) r₁) := cross_moves (argument_ordered cfg sg) ag₁.data
      refine l.same ⟨?_,rfl⟩ emit_reads
      intro p _ b
      dsimp only
      rw [set_other _ _ _ _ b,at_other b]
  cases ros with
  | inl q =>
    simp only [transl_instr] at e
    obtain ⟨i,hi,he⟩ := Res.bind_inversion e
    cases he
    have ne : i ≠ .IR14 := fun x => (preg_of_data q).2.2.1 (by rw [ireg_of_ok hi,x]; rfl)
    refine go _ hc (fun _ => congrArg (fun x : Asm.Code => Res.ok (x ++ [_])) (if_neg ne)) rfl rfl fun r₁ v ag₁ => ?_
    rw [← (callee_address env ag₁ addr free v).2 q i rfl hi]; rfl
  | inr id =>
    simp only [transl_instr,Res.ok.injEq] at e
    subst e
    refine go _ hc (fun _ => rfl) rfl rfl fun r₁ v ag₁ => ?_
    rw [← (callee_address env ag₁ addr free v).1 id rfl]; rfl

theorem return_step
    (hm : MatchX cfg ge te xe (.State s fb sp (.Mreturn :: c) rs m) ⟨r,tm⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (link : Mach.load_stack cfg m sp Tptr f.fn_link_ofs = some s.sp)
    (saved : Mach.load_stack cfg m sp Tptr f.fn_retaddr_ofs = some s.ra) :
    ∃ j t, 0 < j ∧ Runs cfg xe j ⟨r,tm⟩ t ∧ MatchX cfg ge te xe (.Return s f.fn_sig rs m) t := by
  cases hm with
  | @state _ _ _ _ _ _ g tf xf ep n _ _ _ stack built under site pc ag _ mem =>
  have e := built.find
  rw [find] at e; cases e
  obtain ⟨body,le,hc⟩ := site
  rw [transl_code] at body
  obtain ⟨k,_,e⟩ := Res.bind_inversion body
  simp only [transl_instr,Res.ok.injEq] at e
  subst e
  have H := built.here
  obtain ⟨j,r₁,n₁,run,le₁,hd₁,pc₁,ag₁,lr₁⟩ := leave stack built under pc le hc ag mem link saved
  obtain ⟨a,ha,code,_⟩ := H.layout.head hd₁
  cases ha
  simp only [↓reduceIte,List.append_assoc,List.cons_append,List.nil_append] at code
  obtain ⟨run',_,_⟩ := out_jump (m' := tm) H (xs := resultCopies cfg f.fn_sig) pc₁
    (H.layout.bound hd₁) code rfl rfl
  rw [linked_return] at run'
  refine ⟨_,_,Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ j),run.trans run',
    .ret stack ?_ ?_ ?_ mem⟩
  · dsimp only
    rw [set_same,at_ir]
    exact congrArg (arrive xe) ((moves_ir (result_ordered cfg f.fn_sig) r₁ (not_core (.inr rfl))).trans lr₁)
  · dsimp only
    rw [set_other _ _ _ _ (by nofun),at_ir]
    exact (moves_ir (result_ordered cfg f.fn_sig) r₁ (not_core (.inl rfl))).trans ag₁.stack
  · have l : Lands (fixup_result cfg .incoming f.fn_sig) (cross (resultCopies cfg f.fn_sig) rs)
        (moves (fixup_result cfg .outgoing f.fn_sig) r₁) := cross_moves (result_ordered cfg f.fn_sig) ag₁.data
    refine l.same ⟨?_,rfl⟩ emit_reads
    intro p _ b
    dsimp only
    rw [set_other _ _ _ _ b,at_other b]; rfl

/-! ## Entries -/

private theorem sub_repr (p : Int32) (n : Int) : p + I32.repr (-n) = p - I32.repr n := by
  unfold I32.repr
  rw [BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

theorem enter_step (env : Env cfg ge te xe) {m₂ m₃ : Mem}
    (hm : MatchX cfg ge te xe (.Call s fb rs m) ⟨r,tm⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (fixed : f.fn_sig.sig_cc.cc_vararg = none)
    (hsp : sp = Val.offset_ptr s.sp (I32.repr (-f.fn_stacksize)))
    (link : Mach.store_stack cfg m sp Tptr f.fn_link_ofs s.sp = some m₂)
    (saved : Mach.store_stack cfg m₂ sp Tptr f.fn_retaddr_ofs s.ra = some m₃) :
    ∃ j t, 0 < j ∧ Runs cfg xe j ⟨r,tm⟩ t ∧
      MatchX cfg ge te xe (.State s fb sp f.fn_code (Mach.undef_regs destroyed_at_function_entry
        (cross (argumentCopies cfg f.fn_sig) rs)) m₃) t := by
  cases hm with
  | call stack pc lr sp₀ args mem =>
  obtain ⟨tf,xf,built⟩ := env.built find fixed
  have H := built.here
  obtain ⟨sg,size,body,hb,code⟩ := transf_function_inv built.trans
  obtain ⟨b,p,esp⟩ := stack.sp_pointer
  have esp' : sp = Vptr b (p - I32.repr f.fn_stacksize) := by
    rw [hsp,esp]; exact congrArg (Vptr b) (sub_repr _ _)
  obtain ⟨tm₂,link',mem₂⟩ := mem.store_stack link (.inr rfl)
  obtain ⟨tm₃,saved',mem₃⟩ := mem₂.store_stack saved (.inr rfl)
  obtain ⟨_,_,start,place0⟩ := H.layout.start
  have hd₀ : xf.fn_code.drop 0 = fixup_arguments cfg .incoming f.fn_sig ++ xf.fn_code.drop (place cfg tf 0) := by
    rw [place0,start,sg]; simp
  obtain ⟨run₁,le₁,hd₁⟩ := run_copies H emit_copies r tm (n := 0) pc (Nat.zero_le _) hd₀
  have eq₁ : 0 + (emitCopies .incoming (argumentCopies cfg f.fn_sig)).length = place cfg tf 0 := by
    rw [place0,sg,Nat.zero_add]; rfl
  rw [eq₁] at run₁ le₁ hd₁
  obtain ⟨x,hx,codex,next⟩ := H.layout.head (n := 0) code
  change allocate cfg tf.fn_sig f.fn_stacksize f.fn_link_ofs = .ok x at hx
  generalize hr₁ : (moves (emitCopies .incoming (argumentCopies cfg f.fn_sig)) r) = r₁ at run₁
  have ir₁ : ∀ {i : Ireg}, (i = .IR13 ∨ i = .IR14) → r₁.rs (IR i) = r.rs (IR i) := by
    intro i hi; rw [← hr₁]; exact moves_ir (argument_ordered cfg f.fn_sig) r (not_core hi)
  have a₁ : At xf fb (place cfg tf 0) (r₁.at (Vptr fb (I32.repr (place cfg tf 0)))).rs
      (x ++ xf.fn_code.drop (place cfg tf 1)) := ⟨at_pc (rs := r₁.rs),le₁,codex⟩
  rw [esp',esp] at link'
  rw [esp'] at saved'
  obtain ⟨rs₂,seg,_,a₂,sp₂,ip₂,rest₂⟩ := a₁.allocate H (m := tm) (m' := tm₂) (b := b) (p := p) hx
    (by rw [sg]; exact fixed) ((ir₁ (.inl rfl)).trans (sp₀.trans esp)) link'
  obtain ⟨odd₂,run₂⟩ := seg r₁.odd
  rw [← show place cfg tf 1 = place cfg tf 0 + x.length from next] at a₂
  have hd₂ : tf.fn_code.drop 1 = save_lr cfg f.fn_retaddr_ofs (.Pcfi_rel_offset f.fn_retaddr_ofs :: body) := by
    rw [code]; rfl
  have le₂ : 1 ≤ tf.fn_code.length := by rw [code]; simp
  have lr₂ : rs₂ (IR RA) = s.ra := (rest₂ _ (by decide) (by decide) rfl).trans ((ir₁ (.inr rfl)).trans lr)
  let none : ExternalCall := fun _ _ _ _ _ _ _ => False
  obtain ⟨out,steps,atc,keep,short⟩ := save_lr_steps none (at_site H rs₂ le₂ hd₂) (m := tm₂) (m' := tm₃) (by
    rw [at_ir,at_ir,lr₂,show rs₂ (IR SP) = _ from sp₂]; exact saved')
  have cfi : exec_data cfg te.symbols (Mem.valid_pointer tm₃)
      (.Pcfi_rel_offset f.fn_retaddr_ofs) out = some (nextinstr out) := rfl
  obtain ⟨j,r₄,n₄,run₄,le₄,hd₄,eq₄⟩ := replay_to H (r := ⟨rs₂,odd₂⟩) le₂ a₂.pc
    (steps.trans (.cons (atc.calm _ rfl) (atc.step_data cfi none) (.refl _))) (atc.next rfl)
  refine ⟨_,⟨r₄,tm₃⟩,?_,(run₁.trans run₂).trans run₄,
    .state stack built ⟨b,p,esp,esp'⟩ ⟨hb,le₄,hd₄⟩ (by rw [eq₄]; exact at_pc) ?_ ?_ mem₃⟩
  · have : 0 < x.length := by assumption
    omega
  · rw [eq₄]
    refine at_agree ⟨?_,?_⟩
    · exact (keep _ (by decide) rfl).trans (by rw [at_ir,esp']; exact sp₂)
    · intro q
      by_cases he : q = .R12
      · subst q; exact .inl rfl
      rw [Mach.undef_regs_other _ _ _ (by simp [destroyed_at_function_entry, he])]
      have hne : preg_of q ≠ IR .IR12 := fun e => he (preg_of_injective (a₂ := .R12) e)
      have ok : if_preg (preg_of q) = true := by cases q <;> rfl
      obtain ⟨npc, nsp, _⟩ := preg_of_data q
      rw [nextinstr, set_other _ _ _ _ npc, keep _ hne ok, at_other npc, rest₂ _ hne nsp ok]
      have l := args _ find q
      change Lessdef _ ((moves (emitCopies .incoming (argumentCopies cfg f.fn_sig)) r).rs _) at l
      rw [hr₁] at l
      rw [show (r₁.at _).rs (preg_of q) = r₁.rs (preg_of q) from at_other npc]; exact l
  · intro h
    rw [eq₄,at_ir,esp]
    exact (short h).trans ip₂

end LCC.ARM.Flat
