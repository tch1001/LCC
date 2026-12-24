/- Loads and stores on the machine, with every addressing mode. -/
import LCC.AArch64.Machine.Compare

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs₁ : Regset} {m m₁ : Mem} {s s₁ : MState} {e : Env}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 64}

/-! ## Addressing modes -/

theorem baseOk_of (b : Iregsp) (al : b = .XSP → s.sp.toNat % 16 = 0) : baseOk s (sr b) = true := by
  cases b with
  | RR1 r =>
    have := xr_ne r
    simp only [baseOk, sr, bne_iff_ne.mpr this, Bool.true_or]
  | XSP => simp [baseOk, al rfl]

/-- The access at `addr` followed by the update of the base register. -/
def finish (am : Asm.Addressing) (w : BitVec 64) (s : MState) : MState :=
  match am with
  | .ADpreincr b _ | .ADpostincr b _ => s.setRsp (sr b) w
  | _ => s

/-- The registers after writeback. -/
def back (am : Asm.Addressing) (v : Val) (rs : Regset) : Regset :=
  match am with
  | .ADpreincr b _ | .ADpostincr b _ => Asm.set rs (preg_of_iregsp b) v
  | _ => rs

theorem index_exec {a : Access} {o : BitVec 3} {k : Int32} {r : Ireg} {b : Iregsp} {t : Reg} {x : Inst}
    (h : indexAccess a o k (xr r) (sr b) t = some x) (ho : o.getLsbD 1 = true) (al : b = .XSP → s.sp.toNat % 16 = 0) :
    k.toNat ≤ 4 ∧ exec x s = some (access a (s.rsp (sr b) + extendReg o k.toNat (s.r (xr r))) t s).next ∧
      touches x s = [a.touch (s.rsp (sr b) + extendReg o k.toNat (s.r (xr r)))] := by
  unfold indexAccess at h
  have scale : a.scale ≤ 3 := by cases a <;> decide
  split at h
  · rename_i hk
    cases h
    refine ⟨by omega, ?_, by simp only [touches, if_true, ← hk]⟩
    simp only [exec, baseOk_of b al, ho, Bool.and_self, if_true, ← hk]
  · split at h
    · rename_i hk
      subst hk
      cases h
      refine ⟨by decide, ?_, rfl⟩
      simp only [exec, baseOk_of b al, ho, Bool.and_self, if_true, Bool.false_eq_true, if_false]
      rfl
    · contradiction

theorem Safe.load {a : Access} {x : Inst} {addr : Address} (ht : touches x s = [a.touch addr]) (load : a.isLoad = true)
    (h : ∀ k < a.bytes, zones.readable (addr + BitVec.ofNat 64 k)) : Safe zones x s := by
  intro t ht'
  rw [ht, List.mem_singleton] at ht'
  subst ht'
  intro k hk
  simpa [Access.touch, load] using h k hk

theorem Safe.store {a : Access} {x : Inst} {addr : Address} (ht : touches x s = [a.touch addr]) (load : a.isLoad = false)
    (h : ∀ k < a.bytes, zones.writable (addr + BitVec.ofNat 64 k)) : Safe zones x s := by
  intro t ht'
  rw [ht, List.mem_singleton] at ht'
  subst ht'
  intro k hk
  simpa [Access.touch, load] using h k hk

theorem access_exec {a : Access} {t : Reg} {am : Asm.Addressing} {x : Inst} (h : lowerAccess e a t am = some x)
    (st : Regs A rs s) (ok : Linked A rel ge e) (al : Expanded.baseOf am = .XSP → s.sp.toNat % 16 = 0)
    (wb : ∀ b, Expanded.writesBack am = some (preg_of_iregsp b) → a.vector = true ∨ sr b = 31 ∨ sr b ≠ t) :
    ∃ addr v' w', Rep A (Expanded.address rel ge am rs).1 addr ∧ (Expanded.address rel ge am rs).2 = back am v' rs ∧
      Rep A v' w' ∧ (∀ b o, back am v' rs .SP = .Vptr b o → ∃ o', rs .SP = .Vptr b o') ∧
      exec x s = some (finish am w' (access a addr t s)).next ∧ touches x s = [a.touch addr] := by
  have plain : ∀ {addr : Address}, Rep A (Asm.eval_addressing rel ge am rs) addr →
      (∀ rs v, back am v rs = rs) → (Expanded.address rel ge am rs = (Asm.eval_addressing rel ge am rs, rs)) →
      exec x s = some (access a addr t s).next → touches x s = [a.touch addr] → (∀ w s, finish am w s = s) → ∃ addr v' w',
        Rep A (Expanded.address rel ge am rs).1 addr ∧ (Expanded.address rel ge am rs).2 = back am v' rs ∧ Rep A v' w' ∧
        (∀ b o, back am v' rs .SP = .Vptr b o → ∃ o', rs .SP = .Vptr b o') ∧
        exec x s = some (finish am w' (access a addr t s)).next ∧ touches x s = [a.touch addr] := by
    intro addr ha hb he hx ht hf
    refine ⟨addr, .Vundef, 0, by rw [he]; exact ha, by rw [he, hb], trivial, ?_, by rw [hf]; exact hx, ht⟩
    intro b o h
    rw [hb] at h
    exact ⟨o, h⟩
  have wbOk : ∀ b idx, Expanded.writesBack am = some (preg_of_iregsp b) → writebackOk idx a.vector (sr b) t = true := by
    intro b idx hw
    rcases wb b hw with h | h | h <;> simp [writebackOk, h]
  cases am with
  | ADimm b k =>
    have h : offsetAccess a k (sr b) t = some x := h
    have both : exec x s = some (access a (s.rsp (sr b) + k) t s).next ∧ touches x s = [a.touch (s.rsp (sr b) + k)] := by
      unfold offsetAccess at h
      dsimp only at h
      split at h
      · rename_i hk
        cases h
        simp only [exec, touches, baseOk_of b al, if_true, hk, and_self]
      · split at h
        · rename_i hk
          cases h
          simp only [exec, touches, baseOk_of b al, writebackOk, hk, indexed, if_true, BEq.rfl, Bool.true_or, Bool.and_self, and_self]
        · contradiction
    exact plain (addr := s.rsp (sr b) + k) ((st.irsp b).addl (.long k)) (fun _ _ => rfl) rfl both.1 both.2 fun _ _ => rfl
  | ADreg b r =>
    cases Option.some.inj h
    refine plain (addr := s.rsp (sr b) + s.r (xr r)) ((st.irsp b).addl (st.ir r)) (fun _ _ => rfl) rfl ?_ ?_ fun _ _ => rfl
    rotate_left
    · simp [touches, extendReg]
    simp only [exec, baseOk_of b al, show (3 : BitVec 3).getLsbD 1 = true from rfl, Bool.and_self, if_true, Bool.false_eq_true,
      if_false, extendReg]
    simp
  | ADlsl b r k =>
    obtain ⟨hk, hx, ht⟩ := index_exec (s := s) (b := b) h rfl al
    exact plain ((st.irsp b).addl ((st.ir r).shll_const hk)) (fun _ _ => rfl) rfl hx ht fun _ _ => rfl
  | ADsxt b r k =>
    obtain ⟨hk, hx, ht⟩ := index_exec (s := s) (b := b) h rfl al
    exact plain ((st.irsp b).addl ((st.ir r).longofint.shll_const hk)) (fun _ _ => rfl) rfl hx ht fun _ _ => rfl
  | ADuxt b r k =>
    obtain ⟨hk, hx, ht⟩ := index_exec (s := s) (b := b) h rfl al
    exact plain ((st.irsp b).addl ((st.ir r).longofintu.shll_const hk)) (fun _ _ => rfl) rfl hx ht fun _ _ => rfl
  | ADadr b id ofs =>
    obtain ⟨dst, hd, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i hk
      cases h
      refine plain ((st.irsp b).addl (ok.low _ _ _ hd)) (fun _ _ => rfl) rfl ?_ (by simp only [touches, hk]) fun _ _ => rfl
      simp only [exec, baseOk_of b al, if_true, hk]
    · contradiction
  | ADpreincr b k =>
    have h : writebackAccess a .pre k (sr b) t = some x := h
    unfold writebackAccess at h
    split at h
    · rename_i hk
      cases h
      have hv : Rep A (Val.addl (rs (preg_of_iregsp b)) (.Vlong k)) (s.rsp (sr b) + k) := (st.irsp b).addl (.long k)
      refine ⟨_, _, _, hv, rfl, hv, ?_, ?_, by simp only [touches, indexed, hk]⟩
      · intro b' o h
        cases b with
        | RR1 r => exact ⟨o, by simpa [back, Asm.set, preg_of_iregsp] using h⟩
        | XSP => exact stack_sum .XSP rfl (by simpa [back, Asm.set, preg_of_iregsp] using h) (.inl rfl)
      · simp only [exec, baseOk_of b al, wbOk b .pre rfl, hk, indexed, if_true, Bool.and_self]
        rfl
    · contradiction
  | ADpostincr b k =>
    have h : writebackAccess a .post k (sr b) t = some x := h
    unfold writebackAccess at h
    split at h
    · rename_i hk
      cases h
      have hv : Rep A (Val.addl (rs (preg_of_iregsp b)) (.Vlong k)) (s.rsp (sr b) + k) := (st.irsp b).addl (.long k)
      refine ⟨_, _, _, st.irsp b, rfl, hv, ?_, ?_, rfl⟩
      · intro b' o h
        cases b with
        | RR1 r => exact ⟨o, by simpa [back, Asm.set, preg_of_iregsp] using h⟩
        | XSP => exact stack_sum .XSP rfl (by simpa [back, Asm.set, preg_of_iregsp] using h) (.inl rfl)
      · simp only [exec, baseOk_of b al, wbOk b .post rfl, hk, indexed, if_true, Bool.and_self]
        rfl
    · contradiction

/-! ## The assembly side -/

/-- What a load does, whether or not the base register is written back. -/
def Loads (rel : Relocation) (ge : Genv) (chunk : MemoryChunk) (transf : Val → Val) (am : Asm.Addressing) (r : Preg)
    (rs : Regset) (m : Mem) (out : Outcome) : Prop :=
  ∀ rs' m', out = .Next rs' m' → Expanded.writesBack am ≠ some r ∧ ∃ v,
    Mem.loadv chunk m (Expanded.address rel ge am rs).1 = some v ∧ m' = m ∧
      rs' = write (Expanded.address rel ge am rs).2 r (transf v)

theorem loads_expanded (chunk : MemoryChunk) (am : Asm.Addressing) (r : Preg) :
    Loads rel ge chunk (fun v => v) am r rs m (Expanded.load rel ge chunk am r rs m) := by
  intro rs' m' h
  unfold Expanded.load at h
  split at h
  · contradiction
  rename_i ne
  dsimp only at h
  split at h
  · rename_i v hv
    cases h
    exact ⟨ne, v, hv, rfl, rfl⟩
  · contradiction

theorem loads_exec (chunk : MemoryChunk) (transf : Val → Val) (am : Asm.Addressing) (r : Preg) :
    Loads rel ge chunk transf am r rs m (Asm.exec_load rel ge chunk transf am r rs m) := by
  intro rs' m' h
  unfold Asm.exec_load at h
  split at h
  · contradiction
  rename_i v hv
  cases h
  cases am <;> first | contradiction | exact ⟨by simp [Expanded.writesBack], v, hv, rfl, rfl⟩

def Stores (rel : Relocation) (ge : Genv) (chunk : MemoryChunk) (am : Asm.Addressing) (r : Preg)
    (rs : Regset) (m : Mem) (out : Outcome) : Prop :=
  ∀ rs' m', out = .Next rs' m' → Expanded.writesBack am ≠ some r ∧
    Mem.storev chunk m (Expanded.address rel ge am rs).1 (rs r) = some m' ∧
      rs' = nextinstr (Expanded.address rel ge am rs).2

theorem stores_expanded (chunk : MemoryChunk) (am : Asm.Addressing) (r : Preg) :
    Stores rel ge chunk am r rs m (Expanded.store rel ge chunk am r rs m) := by
  intro rs' m' h
  unfold Expanded.store at h
  split at h
  · contradiction
  rename_i ne
  dsimp only at h
  split at h
  · rename_i v hv
    cases h
    exact ⟨ne, hv, rfl⟩
  · contradiction

theorem stores_exec (chunk : MemoryChunk) (am : Asm.Addressing) (r : Preg) :
    Stores rel ge chunk am r rs m (Asm.exec_store rel ge chunk am (rs r) rs m) := by
  intro rs' m' h
  unfold Asm.exec_store at h
  split at h
  · contradiction
  rename_i v hv
  cases h
  cases am <;> first | contradiction | exact ⟨by simp [Expanded.writesBack], hv, rfl⟩

/-! ## One access -/

theorem set_comm {r r' : Preg} (h : r ≠ r') (v v' : Val) :
    Asm.set (Asm.set rs r v) r' v' = Asm.set (Asm.set rs r' v') r v := by
  funext p
  by_cases h₁ : p = r <;> by_cases h₂ : p = r' <;> simp_all [Asm.set]

theorem back_set {am : Asm.Addressing} {r : Preg} (h : Expanded.writesBack am ≠ some r) (v v' : Val) :
    Asm.set (back am v rs) r v' = back am v (Asm.set rs r v') := by
  cases am <;> first | rfl | skip
  all_goals
    simp only [Expanded.writesBack, ne_eq, Option.some.injEq] at h
    exact set_comm h _ _

theorem Regs.finish (h : Regs A rs s) (am : Asm.Addressing) (hv : Rep A v w) : Regs A (back am v rs) (finish am w s) := by
  cases am <;> first | exact h | exact h.setRsp _ hv

theorem back_other {am : Asm.Addressing} {v : Val} {r : Preg} (h : ∀ b, r ≠ preg_of_iregsp b) : back am v rs r = rs r := by
  cases am <;> first | rfl | simp [back, Asm.set, h]

theorem finish_fields (am : Asm.Addressing) (w : BitVec 64) (s : MState) :
    (finish am w s).mem = s.mem ∧ (finish am w s).pc = s.pc ∧ (finish am w s).flags = s.flags := by
  cases am <;> simp only [finish, MState.setRsp, and_self] <;> split <;> exact ⟨rfl, rfl, rfl⟩

theorem Sim.of {x : Inst} (size : Expand.byteSize i = 4) (hs : setsFlags i = false)
    (he : exec x s = some s₁.next) (start : Start A zones rs₁ m₁ s₁) (pc : rs₁ .PC = rs .PC) (pc' : s₁.pc = s.pc)
    (safe : Safe zones x s) (cc : rs₁ (.CR .CC) = rs (.CR .CC)) (flags : s₁.flags = s.flags)
    (sp : ∀ b o, rs₁ .SP = .Vptr b o → ∃ o', rs .SP = .Vptr b o') :
    Sim A zones i [x] rs s (.Next (nextinstr rs₁) m₁) := by
  intro rs' m' eq
  cases eq
  refine ⟨_, .one he safe, ⟨start.regs.next, start.mem, start.layout⟩, ?_, ?_, safe.fixed he, ?_, ?_⟩
  · simp only [nextinstr, Asm.set, if_true, pc]
  · rw [size]
    change s₁.pc + 4 = _
    rw [pc']; rfl
  · intro _ h
    rw [hs] at h
    simpa [nextinstr, Asm.set, MState.next, cc, flags] using h
  · intro _ b o h
    exact sp b o (by simpa [nextinstr, Asm.set] using h)

theorem readBytes_bound (a : Access) (mem : Memory) (addr : Address) (n : Nat) (h : a.bytes = n) :
    readBytes mem addr a.bytes < 2 ^ (8 * n) := h ▸ readBytes_lt _ _ _

theorem Sim.loadX {a : Access} {chunk : MemoryChunk} {rd : Ireg} {am : Asm.Addressing} {transf : Val → Val} {x : Inst}
    {out : Outcome} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.baseOf am = .XSP → s.sp.toNat % 16 = 0) (h : lowerAccess e a (xr rd) am = some x)
    (size : Expand.byteSize i = 4) (hs : setsFlags i = false)
    (hload : a.isLoad = true) (hvec : a.vector = false) (bytes : a.bytes = size_chunk_nat chunk)
    (conv : ∀ v n, n < 2 ^ (8 * a.bytes) → Rep A v (loaded chunk n) → Rep A (transf v) (a.extend n))
    (hout : Loads rel ge chunk transf am (.IR rd) rs m out) : Sim A zones i [x] rs s out := by
  intro rs' m' eq
  obtain ⟨ne, v, hv, rfl, rfl⟩ := hout _ _ eq
  obtain ⟨addr, v', w', ha, hb, hw, sp, ex, ht⟩ := access_exec h st.regs ok al (by
    intro b hb
    right
    cases b with
    | XSP => exact .inl rfl
    | RR1 r => exact .inr fun h => ne (by rw [hb, xr_inj h]; rfl))
  have val : Rep A (transf v) (a.extend (readBytes s.mem addr a.bytes)) :=
    conv _ _ (readBytes_lt _ _ _) (by rw [bytes]; exact st.mem.load hv ha)
  have acc : access a addr (xr rd) s = s.setR (xr rd) (a.extend (readBytes s.mem addr a.bytes)) := by
    simp only [access, hload, hvec, if_true, Bool.false_eq_true, if_false]
  rw [acc] at ex
  obtain ⟨f₁, f₂, f₃⟩ := finish_fields am w' (s.setR (xr rd) (a.extend (readBytes s.mem addr a.bytes)))
  rw [hb, write, back_set ne]
  have regs : Regs A (back am v' (Asm.set rs (.IR rd) (transf v))) _ := (st.regs.setR rd val).finish am hw
  refine Sim.of size hs ex ⟨regs, ?_, st.layout⟩ ?_ ?_ ?_ ?_ ?_ ?_ _ _ rfl
  · rw [f₁, setR_xr]; exact st.mem
  · rw [back_other (by intro b; cases b <;> simp [preg_of_iregsp])]; simp [Asm.set]
  · rw [f₂, setR_xr]
  · exact .load ht hload fun k hk => st.layout.loadable hv ha k (bytes ▸ hk)
  · rw [back_other (by intro b; cases b <;> simp [preg_of_iregsp])]; simp [Asm.set]
  · rw [f₃, setR_xr]
  · intro b o h
    rw [← back_set ne] at h
    exact sp b o (by simpa [Asm.set] using h)

theorem Sim.loadD {a : Access} {chunk : MemoryChunk} {rd : Freg} {am : Asm.Addressing} {x : Inst}
    {out : Outcome} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.baseOf am = .XSP → s.sp.toNat % 16 = 0) (h : lowerAccess e a (dr rd) am = some x)
    (size : Expand.byteSize i = 4) (hs : setsFlags i = false)
    (hload : a.isLoad = true) (hvec : a.vector = true) (bytes : a.bytes = size_chunk_nat chunk)
    (conv : ∀ v n, n < 2 ^ (8 * a.bytes) → Rep A v (loaded chunk n) → Rep A v (a.extend n))
    (hout : Loads rel ge chunk (fun v => v) am (.FR rd) rs m out) : Sim A zones i [x] rs s out := by
  intro rs' m' eq
  obtain ⟨ne, v, hv, rfl, rfl⟩ := hout _ _ eq
  obtain ⟨addr, v', w', ha, hb, hw, sp, ex, ht⟩ := access_exec h st.regs ok al fun _ _ => .inl hvec
  have val : Rep A v (a.extend (readBytes s.mem addr a.bytes)) :=
    conv _ _ (readBytes_lt _ _ _) (by rw [bytes]; exact st.mem.load hv ha)
  have acc : access a addr (dr rd) s = s.setD (dr rd) (a.extend (readBytes s.mem addr a.bytes)) := by
    simp only [access, hload, hvec, if_true]
  rw [acc] at ex
  obtain ⟨f₁, f₂, f₃⟩ := finish_fields am w' (s.setD (dr rd) (a.extend (readBytes s.mem addr a.bytes)))
  rw [hb, write, back_set ne]
  have regs : Regs A (back am v' (Asm.set rs (.FR rd) v)) _ := (st.regs.setD rd val).finish am hw
  refine Sim.of size hs ex ⟨regs, ?_, st.layout⟩ ?_ ?_ ?_ ?_ ?_ ?_ _ _ rfl
  · rw [f₁]; exact st.mem
  · rw [back_other (by intro b; cases b <;> simp [preg_of_iregsp])]; simp [Asm.set]
  · rw [f₂]; rfl
  · exact .load ht hload fun k hk => st.layout.loadable hv ha k (bytes ▸ hk)
  · rw [back_other (by intro b; cases b <;> simp [preg_of_iregsp])]; simp [Asm.set]
  · rw [f₃]; rfl
  · intro b o h
    rw [← back_set ne] at h
    exact sp b o (by simpa [Asm.set] using h)

theorem Sim.store {a : Access} {chunk : MemoryChunk} {r : Preg} {t : Reg} {am : Asm.Addressing} {x : Inst}
    {out : Outcome} (st : Start A zones rs m s) (ok : Linked A rel ge e)
    (al : Expanded.baseOf am = .XSP → s.sp.toNat % 16 = 0) (h : lowerAccess e a t am = some x)
    (size : Expand.byteSize i = 4) (hs : setsFlags i = false)
    (hload : a.isLoad = false) (bytes : a.bytes = size_chunk_nat chunk)
    (other : ∀ b, r ≠ preg_of_iregsp b → a.vector = true ∨ sr b = 31 ∨ sr b ≠ t)
    (hr : Rep A (rs r) (if a.vector then s.d t else s.r t))
    (hout : Stores rel ge chunk am r rs m out) : Sim A zones i [x] rs s out := by
  intro rs' m' eq
  obtain ⟨ne, hv, rfl⟩ := hout _ _ eq
  obtain ⟨addr, v', w', ha, hb, hw, sp, ex, ht⟩ := access_exec h st.regs ok al fun b hb => other b fun h => ne (by rw [hb, h])
  obtain ⟨mem, lay⟩ := st.mem.store st.layout hv ha hr
  have acc : access a addr t s = { s with mem := writeBytes s.mem addr (size_chunk_nat chunk) (if a.vector then s.d t else s.r t) } := by
    simp only [access, hload, Bool.false_eq_true, if_false, bytes]
  rw [acc] at ex
  obtain ⟨f₁, f₂, f₃⟩ := finish_fields am w'
    { s with mem := writeBytes s.mem addr (size_chunk_nat chunk) (if a.vector then s.d t else s.r t) }
  rw [hb]
  have regs : Regs A rs { s with mem := writeBytes s.mem addr (size_chunk_nat chunk) (if a.vector then s.d t else s.r t) } :=
    st.regs.congr (fun _ _ _ => rfl) rfl rfl rfl rfl
  refine Sim.of size hs ex ⟨regs.finish am hw, ?_, lay⟩ ?_ ?_ ?_ ?_ ?_ ?_ _ _ rfl
  · rw [f₁]; exact mem
  · exact back_other (by intro b; cases b <;> simp [preg_of_iregsp])
  · rw [f₂]
  · exact .store ht hload fun k hk => st.layout.storable hv ha k (bytes ▸ hk)
  · exact back_other (by intro b; cases b <;> simp [preg_of_iregsp])
  · rw [f₃]
  · exact sp

end LCC.AArch64.Machine
