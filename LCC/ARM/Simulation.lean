/- State correspondence and the ARM stack discipline. Translation of Mach
   frame operations preserves the very same byte memory in these steps. -/
import LCC.ARM.FrameProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction Asm.ShiftOp

def return_address_offset (cfg : Config) (f : Mach.Function) (c : Mach.Code) (ofs : Ptrofs) : Prop :=
  ∀ tf tc, transf_function cfg f = .ok tf → transl_code cfg f c false = .ok tc →
    ofs.toNat ≤ tf.fn_code.length ∧ tf.fn_code.drop ofs.toNat = tc

def Lessdef (x y : Val) : Prop := x = Vundef ∨ x = y

structure Agree (ms : Mach.regset) (sp : Val) (rs : Regset) : Prop where
  stack : rs (IR SP) = sp
  data : ∀ r, Lessdef (ms r) (rs (preg_of r))

inductive MatchStack (cfg : Config) (ge : Mach.genv) : List Mach.Stackframe → Prop where
  | nil : MatchStack cfg ge []
  | cons {s fb sp ra c f} (stack : MatchStack cfg ge s)
      (find : ge.find_funct_ptr fb = some (.Internal f))
      (offs : return_address_offset cfg f c ra)
      (cont : ∃ k, transl_code cfg f c false = .ok k) :
      MatchStack cfg ge (.Stackframe fb sp (Vptr fb ra) c :: s)

inductive Match (cfg : Config) (ge : Mach.genv) (te : Genv Asm.Fundef) :
    Mach.State → Asm.State → Prop where
  | state {s fb sp c ms m rs f tf tc ep}
      (stack : MatchStack cfg ge s)
      (find : ge.find_funct_ptr fb = some (.Internal f))
      (tfok : transf_function cfg f = .ok tf)
      (body : transl_code cfg f c ep = .ok tc)
      (pc : AtCode te fb tf rs tc)
      (ag : Agree ms sp rs)
      (parent : ep → rs (IR IR12) = Mach.parent_sp s) :
      Match cfg ge te (.State s fb sp c ms m) ⟨rs, m⟩
  | call {s fb ms m rs}
      (stack : MatchStack cfg ge s)
      (ag : Agree ms (Mach.parent_sp s) rs)
      (pc : rs PC = Vptr fb 0)
      (lr : rs (IR RA) = Mach.parent_ra s) :
      Match cfg ge te (.Callstate s fb ms m) ⟨rs, m⟩
  | ret {s ms m rs}
      (stack : MatchStack cfg ge s)
      (ag : Agree ms (Mach.parent_sp s) rs)
      (pc : rs PC = Mach.parent_ra s) :
      Match cfg ge te (.Returnstate s ms m) ⟨rs, m⟩

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef}
  {s : List Mach.Stackframe} {ms : Mach.regset} {rs : Regset}
  {fb b : Block} {f : Mach.Function} {tf : Asm.Function}
  {c : Mach.Code} {tc : Asm.Code} {m m₁ m₂ m₃ : Mem}

theorem EnvMatch.internal (env : EnvMatch cfg ge te)
    (find : ge.find_funct_ptr fb = some (.Internal f)) :
    ∃ tf, te.find_funct_ptr fb = some (.Internal tf) ∧ transf_function cfg f = .ok tf := by
  obtain ⟨_, h, ht⟩ := env.funcs _ _ find
  unfold transf_fundef transf_partial_fundef at ht
  obtain ⟨tf, htf, e⟩ := Res.bind_inversion ht
  cases e
  exact ⟨tf, h, htf⟩

theorem match_initial_states {p : Mach.Program} {tp : Asm.Program} {st : Mach.State}
    (h : transf_program cfg p = .ok tp) (hi : Mach.InitialState cfg p st) :
    ∃ t, Asm.initial_state cfg tp = some t ∧
      Match cfg (Genv.globalenv p) (Genv.globalenv tp) st t := by
  cases hi with
  | initial_state_intro fb m hmem hsym =>
    have hs : (Genv.globalenv tp).symbols tp.prog_main = some fb := by
      rw [(transf_program_inv h).1, Genv.symbols, (globalenv_preserved h).names]
      exact hsym
    simp only [initial_state, init_mem_preserved h, hmem, symbol_address, hs]
    exact ⟨_, rfl, .call .nil ⟨rfl, fun _ => .inl rfl⟩ rfl rfl⟩

theorem match_final_states {st : Mach.State} {t : Asm.State} {n : Int32}
    (hm : Match cfg ge te st t) (hf : Mach.FinalState cfg st n) :
    Asm.final_state t = some n := by
  cases hf with
  | final_state_intro ms m r n loc res =>
    cases hm with
    | @ret _ _ _ rs _ ag pc =>
      change Rpair.One Mreg.R0 = .One r at loc
      cases loc
      have h := ag.data .R0
      rw [res] at h
      obtain h|h := h
      · contradiction
      change Vint n = rs (IR IR0) at h
      change rs PC = Vzero at pc
      simp only [final_state, pc, ← h]
      rfl

theorem exec_return {sp ra : Val} {t : Asm.State}
    (env : EnvMatch cfg ge te)
    (hm : Match cfg ge te (.Returnstate (.Stackframe fb sp ra c :: s) ms m) t) :
    Match cfg ge te (.State s fb sp c ms m) t := by
  cases hm with
  | ret stack ag pc =>
    cases stack with
    | @cons _ _ _ ra _ f stack find offs cont =>
      obtain ⟨k, hk⟩ := cont
      obtain ⟨tf, htf, tr⟩ := env.internal find
      exact .state stack find tr hk
        ⟨ra, pc, htf, (transf_function_inv tr).2.1, offs _ _ tr hk⟩ ag (by simp)

theorem exec_function_internal (env : EnvMatch cfg ge te) (ext : ExternalCall)
    (hm : Match cfg ge te (.Callstate s fb ms m) ⟨rs,m⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (alloc : Mem.alloc m 0 f.fn_stacksize = (m₁,b))
    (link : Mach.store_stack cfg m₁ (Vptr b 0) Tptr f.fn_link_ofs (Mach.parent_sp s) = some m₂)
    (save : Mach.store_stack cfg m₂ (Vptr b 0) Tptr f.fn_retaddr_ofs (Mach.parent_ra s) = some m₃) :
    ∃ out, Progress cfg te ext ⟨rs,m⟩ ⟨out,m₃⟩ ∧ Match cfg ge te
      (.State s fb (Vptr b 0) f.fn_code (Mach.undef_regs destroyed_at_function_entry ms) m₃)
      ⟨out,m₃⟩ := by
  cases hm with
  | call stack ag pc lr =>
    obtain ⟨tf, htf, tr⟩ := env.internal find
    obtain ⟨_, size, body, hb, code⟩ := transf_function_inv tr
    let r1 := nextinstr (set (set rs (IR IR12) (rs (IR SP))) (IR SP) (Vptr b 0))
    have start : AtCode te fb tf rs tf.fn_code := ⟨0, pc, htf, size, Nat.zero_le _, rfl⟩
    rw [code] at start
    have e : exec_instr cfg te.symbols tf (Pallocframe f.fn_stacksize f.fn_link_ofs) rs m =
        some ⟨r1,m₂⟩ := by
      change exec_misc cfg te.symbols tf (Pallocframe f.fn_stacksize f.fn_link_ofs) rs m = _
      change Memory.storev cfg .Mint32 m₁ (Val.offset_ptr (Vptr b 0) f.fn_link_ofs)
        (Mach.parent_sp s) = some m₂ at link
      rw [← ag.stack] at link
      unfold SP at link
      simp only [exec_misc, alloc]
      rw [link]
      rfl
    have hsp : r1 (IR SP) = Vptr b 0 := rfl
    have hlr : r1 (IR RA) = Mach.parent_ra s := lr
    obtain ⟨r2, run, atc, keep, short⟩ := save_lr_steps ext
      (start.next (rs' := r1) rfl) (m := m₂) (m' := m₃) (by rw [hsp, hlr]; exact save)
    have cfi : exec_data cfg te.symbols (Mem.valid_pointer m₃)
        (Pcfi_rel_offset f.fn_retaddr_ofs) r2 = some (nextinstr r2) := rfl
    refine ⟨_, .cons (start.step e ext) (run.silent.trans (.cons (atc.step_data cfi ext) (.refl _))),
      .state stack find tr hb (atc.next rfl) ⟨?_, ?_⟩ ?_⟩
    · exact (keep _ (by decide) rfl).trans hsp
    · intro r
      by_cases he : r = .R12
      · subst r; exact .inl rfl
      rw [Mach.undef_regs_other _ _ _ (by simp [destroyed_at_function_entry, he])]
      have hne : preg_of r ≠ IR IR12 := fun e => he (preg_of_injective (a₂ := .R12) e)
      have h12 := keep _ hne (by cases r <;> rfl)
      obtain ⟨npc, nsp, _⟩ := preg_of_data r
      rw [nextinstr, set_other _ _ _ _ npc, h12]
      unfold r1 nextinstr
      rw [set_other _ _ _ _ npc, set_other _ _ _ _ nsp, set_other _ _ _ _ hne]
      exact ag.data r
    · intro h
      exact (short h).trans ag.stack


theorem freeframe_steps {pos : Ptrofs} (ext : ExternalCall)
    (ag : Agree ms (Vptr b pos) rs)
    (atc : AtCode te fb tf rs (loadind_int cfg SP f.fn_retaddr_ofs RA
      (Pfreeframe f.fn_stacksize f.fn_link_ofs :: tc)))
    (link : Mach.load_stack cfg m (Vptr b pos) Tptr f.fn_link_ofs = some (Mach.parent_sp s))
    (saved : Mach.load_stack cfg m (Vptr b pos) Tptr f.fn_retaddr_ofs = some (Mach.parent_ra s))
    (free : Mem.free m b 0 f.fn_stacksize = some m₁) :
    ∃ out, Silent cfg te ext ⟨rs,m⟩ ⟨out,m₁⟩ ∧ AtCode te fb tf out tc ∧
      Agree ms (Mach.parent_sp s) out ∧ out (IR RA) = Mach.parent_ra s := by
  obtain ⟨mid, steps, pc, restored, keep⟩ := loadind_int_steps SP RA (Mach.parent_ra s)
    ext atc (m := m) (by rw [ag.stack]; exact saved)
  have sp : mid (IR IR13) = Vptr b pos :=
    (keep (IR SP) (by decide) (by decide) rfl).trans ag.stack
  let out := nextinstr (set mid (IR SP) (Mach.parent_sp s))
  have e : exec_instr cfg te.symbols tf (Pfreeframe f.fn_stacksize f.fn_link_ofs) mid m =
      some ⟨out,m₁⟩ := by
    change exec_misc cfg te.symbols tf (Pfreeframe f.fn_stacksize f.fn_link_ofs) mid m = _
    change Memory.loadv cfg .Mint32 m (Val.offset_ptr (Vptr b pos) f.fn_link_ofs) =
      some (Mach.parent_sp s) at link
    simp only [exec_misc, sp, link, free]
    rfl
  refine ⟨out, steps.silent.trans (.cons (pc.step e ext) (.refl _)), pc.next rfl,
    ⟨rfl, ?_⟩, restored⟩
  intro r
  obtain ⟨npc, nsp, nra, _⟩ := preg_of_data r
  unfold out nextinstr
  rw [set_other _ _ _ _ npc, set_other _ _ _ _ nsp, keep _ nra nra (by cases r <;> rfl)]
  exact ag.data r

theorem exec_Mreturn {pos : Ptrofs} (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb (Vptr b pos) (.Mreturn :: c) ms m) ⟨rs,m⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (link : Mach.load_stack cfg m (Vptr b pos) Tptr f.fn_link_ofs = some (Mach.parent_sp s))
    (saved : Mach.load_stack cfg m (Vptr b pos) Tptr f.fn_retaddr_ofs = some (Mach.parent_ra s))
    (free : Mem.free m b 0 f.fn_stacksize = some m₁) :
    ∃ out, Progress cfg te ext ⟨rs,m⟩ ⟨out,m₁⟩ ∧
      Match cfg ge te (.Returnstate s ms m₁) ⟨out,m₁⟩ := by
  cases hm with
  | @state _ _ _ _ _ _ _ _ tf _ ep stack hf tr body pc ag _ =>
    rw [find] at hf
    cases hf
    rw [transl_code] at body
    obtain ⟨k, _, e⟩ := Res.bind_inversion body
    change Res.ok (loadind_int cfg SP f.fn_retaddr_ofs RA
      (Pfreeframe f.fn_stacksize f.fn_link_ofs :: Pbreg RA f.fn_sig :: k)) = _ at e
    cases e
    obtain ⟨mid, steps, pos', ag', lr⟩ := freeframe_steps ext ag pc link saved free
    have jump : exec_instr cfg te.symbols tf (Pbreg RA f.fn_sig) mid m₁ =
        some ⟨set mid PC (mid (IR RA)), m₁⟩ := rfl
    refine ⟨_, steps.then_progress (.cons (pos'.step jump ext) (.refl _)), .ret stack ⟨ag'.stack, ?_⟩ lr⟩
    intro r
    rw [set_other _ _ _ _ (preg_of_data r).1]
    exact ag'.data r

end LCC.ARM.Asmgen
