/- Direct and register-indirect calls including tail calls. -/
import LCC.ARM.Simulation

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction

variable {cfg : Config} {ge : Mach.genv} {te : Genv Asm.Fundef}
  {s : List Mach.Stackframe} {ms : Mach.regset} {rs : Regset}
  {fb b callee : Block} {f : Mach.Function} {tf : Asm.Function}
  {c : Mach.Code} {tc : Asm.Code} {m m₁ : Mem} {sp : Val}
  {sg : Signature} {ros : Sum Mreg Ident} {ra : Ptrofs}

theorem ireg_of_ok {r : Mreg} {i : Ireg} (h : ireg_of r = .ok i) : preg_of r = IR i := by
  unfold ireg_of at h
  split at h <;> simp_all

theorem EnvMatch.symbols (env : EnvMatch cfg ge te) : te.symbols = ge.symbols := by
  funext id
  exact congrArg (PTree.get id) env.names

theorem find_symbol (env : EnvMatch cfg ge te) {id : Ident}
    (h : Mach.find_function_ptr ge (.inr id) ms = some callee) :
    symbol_address te.symbols id 0 = Vptr callee 0 := by
  change ge.symbols id = some callee at h
  simp [symbol_address, env.symbols, h]

theorem find_register {r : Mreg} {i : Ireg} (ag : Agree ms sp rs)
    (h : Mach.find_function_ptr ge (.inl r) ms = some callee)
    (hr : ireg_of r = .ok i) : rs (IR i) = Vptr callee 0 := by
  have val := ag.data r
  rw [ireg_of_ok hr] at val
  simp only [Mach.find_function_ptr] at h
  split at h <;> try contradiction
  next b ofs hval =>
    split at h <;> try contradiction
    next hz =>
      cases h
      have := eq_of_beq hz
      rw [hval, this] at val
      exact (val.resolve_left (by simp)).symm

theorem AtCode.after_call {i : Asm.Instruction}
    (atc : AtCode te fb tf rs (i :: tc))
    (tr : transf_function cfg f = .ok tf) (cont : transl_code cfg f c false = .ok tc) :
    return_address_offset cfg f c (I32.repr ((tf.fn_code.length - tc.length : Nat) : Int)) ∧
    ∀ ra, return_address_offset cfg f c ra → Val.add (rs PC) Vone = Vptr fb ra := by
  obtain ⟨ofs, hpc, _, size, _, drop⟩ := atc
  have n : ofs.toNat < tf.fn_code.length := by
    have := congrArg List.length drop
    simp only [List.length_drop, List.length_cons] at this
    omega
  rw [List.drop_eq_getElem_cons n] at drop
  have hk := (List.cons.inj drop).2
  have len := congrArg List.length hk
  simp only [List.length_drop] at len
  have plus : (I32.add ofs 1).toNat = ofs.toNat + 1 := by
    rw [I32.add, BitVec.toNat_add, show (1 : Int32).toNat = 1 by decide]
    apply Nat.mod_eq_of_lt
    unfold I32.max_unsigned at size
    omega
  constructor
  · intro g code hg hc
    rw [tr] at hg
    rw [cont] at hc
    cases hg
    cases hc
    have eq : I32.repr ((tf.fn_code.length - tc.length : Nat) : Int) = I32.add ofs 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [plus, show tf.fn_code.length - tc.length = ofs.toNat + 1 by omega]
      change (BitVec.ofInt 32 (↑(ofs.toNat + 1))).toNat = _
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      unfold I32.max_unsigned at size
      omega
    rw [eq, plus]
    exact ⟨n, hk⟩
  · intro ra hr
    obtain ⟨le, dr⟩ := hr _ _ tr cont
    have := congrArg List.length dr
    simp only [List.length_drop] at this
    rw [hpc]
    change Vptr fb (I32.add ofs 1) = _
    congr 1
    apply BitVec.eq_of_toNat_eq
    omega

theorem exec_Mcall (env : EnvMatch cfg ge te) (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mcall sg ros :: c) ms m) ⟨rs,m⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (addr : Mach.find_function_ptr ge ros ms = some callee)
    (ret : return_address_offset cfg f c ra) :
    ∃ out, Progress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧ Match cfg ge te
      (.Callstate (.Stackframe fb sp (Vptr fb ra) c :: s) callee ms m) ⟨out,m⟩ := by
  cases hm with
  | @state _ _ _ _ _ _ _ _ tf _ ep stack hf tr body pc ag _ =>
    rw [find] at hf
    cases hf
    rw [transl_code] at body
    obtain ⟨k, cont, e⟩ := Res.bind_inversion body
    change transl_code cfg f c false = .ok k at cont
    let out := set (set rs (IR RA) (Val.add (rs PC) Vone)) PC (Vptr callee 0)
    have aux : ∃ i, AtCode te fb tf rs (i :: k) ∧
        exec_instr cfg te.symbols tf i rs m = some ⟨out,m⟩ := by
      cases ros with
      | inl r =>
        change (do return Pblreg (← ireg_of r) sg :: k : Res Code) = _ at e
        obtain ⟨i, hi, he⟩ := Res.bind_inversion e
        cases he
        refine ⟨_, pc, ?_⟩
        unfold out
        rw [← find_register ag addr hi]
        rfl
      | inr id =>
        change Res.ok (Pblsymb id sg :: k) = _ at e
        cases e
        refine ⟨_, pc, ?_⟩
        unfold out
        rw [← find_symbol env addr]
        rfl
    obtain ⟨i, atc, exec⟩ := aux
    refine ⟨out, .cons (atc.step exec ext) (.refl _),
      .call (.cons stack find ret ⟨k,cont⟩) ⟨ag.stack, ?_⟩ rfl
        ((atc.after_call tr cont).2 _ ret)⟩
    intro r
    unfold out
    rw [set_other _ _ _ _ (preg_of_data r).1, set_other _ _ _ _ (preg_of_data r).2.2.1]
    exact ag.data r

theorem exec_Mtailcall {pos : Ptrofs} (env : EnvMatch cfg ge te) (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb (Vptr b pos) (.Mtailcall sg ros :: c) ms m) ⟨rs,m⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (addr : Mach.find_function_ptr ge ros ms = some callee)
    (link : Mach.load_stack cfg m (Vptr b pos) Tptr f.fn_link_ofs = some (Mach.parent_sp s))
    (saved : Mach.load_stack cfg m (Vptr b pos) Tptr f.fn_retaddr_ofs = some (Mach.parent_ra s))
    (free : Mem.free m b 0 f.fn_stacksize = some m₁) :
    ∃ out, Progress cfg te ext ⟨rs,m⟩ ⟨out,m₁⟩ ∧
      Match cfg ge te (.Callstate s callee ms m₁) ⟨out,m₁⟩ := by
  cases hm with
  | @state _ _ _ _ _ _ _ _ tf _ ep stack hf tr body pc ag _ =>
    rw [find] at hf
    cases hf
    rw [transl_code] at body
    obtain ⟨k, _, e⟩ := Res.bind_inversion body
    have aux : ∃ i, AtCode te fb tf rs (loadind_int cfg SP f.fn_retaddr_ofs RA
        (Pfreeframe f.fn_stacksize f.fn_link_ofs :: i :: k)) ∧
        ∀ mid, Agree ms (Mach.parent_sp s) mid →
        exec_instr cfg te.symbols tf i mid m₁ = some ⟨set mid PC (Vptr callee 0),m₁⟩ := by
      cases ros with
      | inl r =>
        simp only [transl_instr] at e
        obtain ⟨i, hi, he⟩ := Res.bind_inversion e
        cases he
        refine ⟨_, pc, ?_⟩
        intro mid ag'
        rw [← find_register ag' addr hi]
        rfl
      | inr id =>
        change Res.ok (loadind_int cfg SP f.fn_retaddr_ofs RA
          (Pfreeframe f.fn_stacksize f.fn_link_ofs :: Pbsymb id sg :: k)) = _ at e
        cases e
        refine ⟨_, pc, ?_⟩
        intro mid _
        rw [← find_symbol env addr]
        rfl
    obtain ⟨i, start, exec⟩ := aux
    obtain ⟨mid, steps, atc, ag', lr⟩ := freeframe_steps ext ag start link saved free
    refine ⟨_, steps.then_progress (.cons (atc.step (exec _ ag') ext) (.refl _)),
      .call stack ⟨ag'.stack, ?_⟩ rfl lr⟩
    intro r
    rw [set_other _ _ _ _ (preg_of_data r).1]
    exact ag'.data r

end LCC.ARM.Asmgen
