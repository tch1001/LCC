/- Paths of expanded code at calls and exits: the copies, the jump, and the
   release of the frame. -/
import LCC.ARM.FlatPlain

namespace LCC.ARM.Flat
open Asm Asmexpand Preg Asmgen Expanded

variable [Offsets] {cfg : Config} {ge : Mach.genv} {te xe : Genv Asm.Fundef} {ext : ExternalCall}
  {fb : Block} {sp : Val} {ms : Mach.regset} {r r' : Regs} {m m' tm : Mem} {i : Asm.Instruction}
  {c k code : Asm.Code} {n q : Nat} {f : Mach.Function} {tf xf : Asm.Function} {s : Stack}
  {rs' out : Regset}

/-! ## Copies do not read the link register -/

structure Same (r r' : Regs) : Prop where
  rs : ∀ p, p ≠ IR .IR14 → p ≠ PC → r'.rs p = r.rs p
  odd : r'.odd = r.odd

def reads : Asm.Instruction → Bool
  | .Pfcpy_fi _ a => a != .IR14
  | .Pfcpy_fii _ a b => a != .IR14 && b != .IR14
  | i => isCopy i

private theorem core_reg (i : Nat) : (coreReg i != .IR14) = true := by
  unfold coreReg; split <;> rfl

theorem emit_reads {dir : Direction} {xs : List Copy} : ∀ i ∈ emitCopies dir xs, reads i = true := by
  intro i h
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  cases a <;> cases dir <;> simp only [Copy.emit] at h <;> (try split at h) <;> simp at h <;>
    subst h <;> simp [reads,isCopy,core_reg]

namespace Same

theorem get (h : Same r r') (s : Freg × Bool) : r'.get s = r.get s := by
  simp [Regs.get,h.rs,h.odd]

theorem set (h : Same r r') (s : Freg × Bool) (v : Val) : Same (r.set s v) (r'.set s v) := by
  constructor
  · intro p a b
    unfold Regs.set
    split <;> by_cases e : p = FR s.1 <;> simp [Asm.set,e,h.rs p a b,h.rs]
  · unfold Regs.set
    split <;> simp [Regs.setOdd,h.odd,h.get]

theorem move (h : Same r r') (hi : reads i = true) :
    ∃ s s', r.move i = some s ∧ r'.move i = some s' ∧ Same s s' := by
  have put : ∀ (d : Preg) (v : Val) {a b : Regset}, (∀ p, p ≠ IR .IR14 → p ≠ PC → b p = a p) →
      ∀ p, p ≠ IR .IR14 → p ≠ PC → Asm.set b d v p = Asm.set a d v p := by
    intro d v a b h p x y
    by_cases e : p = d <;> simp [Asm.set,e,h p x y]
  cases i <;> first | (cases hi; done) | skip
  case Pfcpyd d a =>
    refine ⟨_,_,rfl,rfl,?_,by simp [Regs.setOdd,h.odd]⟩
    rw [h.rs (FR a) nofun nofun]; exact put _ _ h.rs
  case Pfcpy_sf => refine ⟨_,_,rfl,rfl,?_⟩; rw [h.get]; exact h.set _ _
  case Pfcpy_fs => refine ⟨_,_,rfl,rfl,?_⟩; rw [h.get]; exact h.set _ _
  case Pfcpy_if => refine ⟨_,_,rfl,rfl,?_,h.odd⟩; rw [h.get]; exact put _ _ h.rs
  case Pfcpy_fi d a =>
    refine ⟨_,_,rfl,rfl,?_⟩
    rw [h.rs (IR a) (by simpa [reads] using hi) nofun]; exact h.set _ _
  case Pfcpy_iif =>
    refine ⟨_,_,rfl,rfl,?_,h.odd⟩
    rw [h.get,h.get]; exact put _ _ (put _ _ h.rs)
  case Pfcpy_fii d a b =>
    simp only [reads,Bool.and_eq_true,bne_iff_ne,ne_eq] at hi
    refine ⟨_,_,rfl,rfl,?_,?_⟩
    · rw [h.rs (IR a) (by simpa using hi.1) nofun,h.rs (IR b) (by simpa using hi.2) nofun]
      exact put _ _ h.rs
    · rw [h.rs (IR b) (by simpa using hi.2) nofun]; simp [Regs.setOdd,h.odd]

theorem moves (h : Same r r') (hc : ∀ i ∈ code, reads i = true) :
    Same (Expanded.moves code r) (Expanded.moves code r') := by
  induction code generalizing r r' with
  | nil => exact h
  | cons i code ih =>
    obtain ⟨s,s',e,e',h⟩ := h.move (hc i (by simp))
    have c : ∀ x, Expanded.moves (i :: code) x = Expanded.moves code ((x.move i).getD x) := fun _ => rfl
    rw [c,c,e,e']
    exact ih h fun j hj => hc j (List.mem_cons_of_mem _ hj)

end Same

theorem Lands.same {rs : Mach.regset} (l : Lands code rs r) (h : Same r r')
    (hc : ∀ i ∈ code, reads i = true) : Lands code rs r' := by
  intro q
  rw [(h.moves hc).rs _ (preg_of_data q).2.2.1 (preg_of_data q).1]
  exact l q

/-! ## Jumps -/

def leaves : Asm.Instruction → Bool
  | .Pbsymb .. | .Pbreg .. | .Pblsymb .. | .Pblreg .. => true
  | _ => false

theorem exec_leave (hi : leaves i = true) (e : exec_instr cfg xe.symbols xf i r.rs m = some ⟨rs',m'⟩) :
    Expanded.exec cfg xe.symbols xf i ⟨r,m⟩ = some ⟨⟨rs',r.odd⟩,m'⟩ := by
  cases i <;> first
    | (cases hi; done)
    | (cases e; rfl)

theorem arrive_function (b : Block) : arrive xe (Vptr b 0) = Vptr b 0 := by
  simp only [arrive,Offsets.found_zero]
  split <;> rfl

/-- A jump to the first instruction of a function. -/
theorem linked_function {t : Expanded.State} {o : Freg → Val} {b : Block} (no : calls i = false) :
    linked xe xf i t ⟨⟨set out PC (Vptr b 0),o⟩,m⟩ = ⟨⟨set out PC (Vptr b 0),o⟩,m⟩ := by
  have e : set (set out PC (Vptr b 0)) PC (Vptr b 0) = set out PC (Vptr b 0) := by
    funext p; by_cases h : p = PC <;> simp [Asm.set,h]
  cases i <;> first | rfl | (cases no; done) | skip
  simp only [linked,set_same,arrive_function,e]

/-- A jump back to the caller. -/
theorem linked_return {t : Expanded.State} {o : Freg → Val} {v : Val} {a : Ireg} {sg : Signature} :
    linked xe xf (.Pbreg a sg) t ⟨⟨set out PC v,o⟩,m⟩ = ⟨⟨set out PC (arrive xe v),o⟩,m⟩ := by
  have e : ∀ w, set (set out PC v) PC w = set out PC w := by
    intro w; funext p; by_cases h : p = PC <;> simp [Asm.set,h]
  simp only [linked,set_same,e]

theorem linked_call {o : Freg → Val} {b : Block} {v : Val} (yes : calls i = true) (small : (q : Int) ≤ I32.max_unsigned) :
    linked xe xf i ⟨r.at (Vptr fb (I32.repr q)),m⟩ ⟨⟨set (set out (IR RA) v) PC (Vptr b 0),o⟩,m'⟩ =
      ⟨⟨set (set out (IR RA) (Vptr fb (Offsets.saved xf.fn_code (q+1)))) PC (Vptr b 0),o⟩,m'⟩ := by
  change linked xe xf i _ ⟨⟨set (set out (IR .IR14) v) PC (Vptr b 0),o⟩,m'⟩ =
      ⟨⟨set (set out (IR .IR14) (Vptr fb (Offsets.saved xf.fn_code (q+1)))) PC (Vptr b 0),o⟩,m'⟩
  have e : ∀ w w' : Val, set (set (set (set out (IR .IR14) v) PC w') (IR .IR14) w) PC w' =
      set (set out (IR .IR14) w) PC w' := by
    intro w w'; funext p
    by_cases h : p = PC
    · simp [Asm.set,h]
    · by_cases h' : p = IR .IR14 <;> simp [Asm.set,h,h']
  have l : linkAddress xf ((r.at (Vptr fb (I32.repr q))).rs PC) = Vptr fb (Offsets.saved xf.fn_code (q+1)) := by
    rw [show (r.at (Vptr fb (I32.repr q))).rs PC = Vptr fb (I32.repr q) from at_pc (rs := r.rs),linkAddress,repr_toNat small]
  cases i <;> first
    | (cases yes; done)
    | simp only [linked,l,set_other _ _ _ PC (show PC ≠ IR .IR14 by nofun),set_same,arrive_function,e]

/-- Copies on the way out, then a jump. -/
theorem out_jump (H : Here cfg te xe fb tf xf) {xs : List Copy} (hx : r.rs PC = Vptr fb (I32.repr q))
    (le : q ≤ xf.fn_code.length) (hc : xf.fn_code.drop q = emitCopies .outgoing xs ++ i :: k)
    (hi : leaves i = true)
    (e : exec_instr cfg xe.symbols xf i
      (at_ (moves (emitCopies .outgoing xs) r).rs
        (Vptr fb (I32.repr ((q + (emitCopies .outgoing xs).length : Nat) : Int)))) m = some ⟨rs',m'⟩) :
    Runs cfg xe ((emitCopies .outgoing xs).length + 1) ⟨r,m⟩
      (linked xe xf i ⟨(moves (emitCopies .outgoing xs) r).at
          (Vptr fb (I32.repr ((q + (emitCopies .outgoing xs).length : Nat) : Int))),m⟩
        ⟨⟨rs',(moves (emitCopies .outgoing xs) r).odd⟩,m'⟩) ∧
    q + (emitCopies .outgoing xs).length + 1 ≤ xf.fn_code.length ∧
    xf.fn_code.drop (q + (emitCopies .outgoing xs).length + 1) = k := by
  obtain ⟨run,le',code'⟩ := run_copies H emit_copies r m hx le hc
  have lt : q + (emitCopies .outgoing xs).length < xf.fn_code.length := by
    have := congrArg List.length code'
    simp at this; omega
  refine ⟨run.trans (.one (advance_linked (at_code H (at_pc (rs := (moves (emitCopies .outgoing xs) r).rs)) le' code') ?_)),lt,?_⟩
  · exact exec_leave (r := (moves (emitCopies .outgoing xs) r).at _) hi e
  · rw [← List.drop_drop,code']; rfl

/-! ## Plain paths -/

theorem replay_to (H : Here cfg te xe fb tf xf) (le : n ≤ tf.fn_code.length)
    (pc : r.rs PC = pc_at cfg fb tf n)
    (run : Quiet cfg te ext ⟨at_ r.rs (Vptr fb (I32.repr n)),m⟩ ⟨out,m'⟩)
    (atc : AtCode te fb tf out k) :
    ∃ j r' n', Runs cfg xe j ⟨r,m⟩ ⟨r',m'⟩ ∧ n' ≤ tf.fn_code.length ∧ tf.fn_code.drop n' = k ∧
      r'.rs = at_ out (pc_at cfg fb tf n') := by
  have fol : Follows cfg fb tf r.rs (at_ r.rs (Vptr fb (I32.repr n))) :=
    ⟨n,le,at_pc,by rw [at_at,← show r.rs PC = Vptr fb (I32.repr (place cfg tf n)) from pc,at_self]⟩
  obtain ⟨j,xs',odd',run,n',hn',pc',eq⟩ := replay H run fol r.odd
  obtain ⟨ofs,ep',_,_,_,hc⟩ := atc
  have e : I32.repr n' = ofs := (Val.Vptr.inj (pc'.symm.trans ep')).2
  have small := H.small
  rw [← e,repr_toNat (by omega)] at hc
  exact ⟨j,⟨xs',odd'⟩,n',run,hn',hc,eq⟩

theorem at_site (H : Here cfg te xe fb tf xf) (rs : Regset) (le : n ≤ tf.fn_code.length)
    (hc : tf.fn_code.drop n = k) : AtCode te fb tf (at_ rs (Vptr fb (I32.repr n))) k := by
  have small := H.small
  refine ⟨_,at_pc,H.find,small,?_,?_⟩ <;> rw [repr_toNat (by omega)]
  · exact le
  · exact hc

theorem Stacks.ra_defined (h : Stacks cfg ge te xe s) : s.ra ≠ Vundef := by
  cases h with
  | base => simp [Stack.ra,Vnullptr,Vzero]
  | frame _ _ _ _ ret => rw [Stack.ra,ret]; simp

/-- The saved registers are loaded and the frame is released. -/
theorem leave (stack : Stacks cfg ge te xe s) (built : Built cfg ge te xe fb f tf xf) (under : Below f s sp)
    (pc : r.rs PC = pc_at cfg fb tf n) (le : n ≤ tf.fn_code.length)
    (hc : tf.fn_code.drop n = loadind_int cfg SP f.fn_retaddr_ofs RA
      (.Pfreeframe f.fn_stacksize f.fn_link_ofs :: k))
    (ag : Agree ms sp r.rs) (mem : Extends m tm)
    (link : Mach.load_stack cfg m sp Tptr f.fn_link_ofs = some s.sp)
    (saved : Mach.load_stack cfg m sp Tptr f.fn_retaddr_ofs = some s.ra) :
    ∃ j r' n', Runs cfg xe j ⟨r,tm⟩ ⟨r',tm⟩ ∧ n' ≤ tf.fn_code.length ∧ tf.fn_code.drop n' = k ∧
      r'.rs PC = pc_at cfg fb tf n' ∧ Agree ms s.sp r'.rs ∧ r'.rs (IR RA) = s.ra := by
  have H := built.here
  have size := (transf_function_inv built.trans).2.1
  have sg := (transf_function_inv built.trans).1
  obtain ⟨b,p,esp,rfl⟩ := under
  obtain ⟨mid,steps,atc,restored,keep⟩ := loadind_int_steps (ext := fun _ _ _ _ _ _ _ => False) SP RA s.ra
    (at_site H r.rs le hc) (m := tm) (by
      have := mem.load_frame saved stack.ra_defined
      rw [at_ir,ag.stack]; exact this)
  obtain ⟨j,r₁,n₁,run,le₁,code₁,eq₁⟩ := replay_to H le pc steps atc
  obtain ⟨x,hx,codex,next⟩ := H.layout.head code₁
  change release cfg tf.fn_sig f.fn_stacksize f.fn_link_ofs = .ok x at hx
  have sp₁ : r₁.rs (IR SP) = Vptr b (p - I32.repr f.fn_stacksize) := by
    rw [eq₁,at_ir,keep _ (by decide) (by decide) rfl,at_ir]; exact ag.stack
  have here : At xf fb (place cfg tf n₁) r₁.rs (x ++ xf.fn_code.drop (place cfg tf (n₁+1))) :=
    ⟨by rw [eq₁]; exact at_pc,H.layout.bound code₁,codex⟩
  have ld := mem.load_frame link (by rw [esp]; simp)
  rw [esp] at ld
  obtain ⟨rs₂,seg,at₂,sp₂,keep₂⟩ := here.release H (m := tm) hx (by rw [sg]; exact built.fixed) sp₁ ld
  obtain ⟨odd₂,run₂⟩ := seg r₁.odd
  have lt : n₁ < tf.fn_code.length := by
    have := congrArg List.length code₁
    simp at this; omega
  have rest : ∀ q, q ≠ IR SP → q ≠ IR RA → if_preg q = true → rs₂ q = r.rs q := by
    intro q a b ok
    rw [keep₂ q a ok,eq₁,at_other (by intro e; subst e; cases ok),keep q b b ok,
      at_other (by intro e; subst e; cases ok)]
  refine ⟨_,⟨rs₂,odd₂⟩,n₁+1,run.trans run₂,lt,?_,?_,⟨by rw [esp]; exact sp₂,?_⟩,?_⟩
  · rw [← List.drop_drop,code₁]; rfl
  · rw [pc_at,next]; exact at₂.pc
  · intro q
    obtain ⟨_,nsp,nra,_⟩ := preg_of_data q
    change Lessdef _ (rs₂ _)
    rw [rest _ nsp nra (by cases q <;> rfl)]
    exact ag.data q
  · change rs₂ _ = _
    rw [keep₂ _ (by decide) rfl,eq₁,at_ir]; exact restored

end LCC.ARM.Flat
