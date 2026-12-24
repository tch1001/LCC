/- Instructions that take several machine instructions. -/
import LCC.AArch64.Machine.Jumps
import LCC.AArch64.Machine.Floating

namespace LCC.AArch64.Machine
open Asm

variable {A : Place} {zones : Zones} {rs rs₀ rs' : Regset} {m m' : Mem} {s s' : MState} {e : Env}
  {l : List Inst} {rel : Relocation} {ge : Genv} {f : Function} {i : Instruction} {v : Val} {w : BitVec 64}
  {b : Block} {o : Ptrofs} {base : Address} {img : Image} {library : Address → Option ExternalFunction} {lbl : Label}

theorem set_twice (s : MState) (r : Ireg) (a b : BitVec 64) : ((s.setR (xr r) a).next).setR (xr r) b = (s.setR (xr r) b).next := by
  simp only [setR_xr, MState.next]
  congr 1
  funext n
  simp only [upd]
  split <;> rfl

theorem r_set (s : MState) (r : Ireg) (a : BitVec 64) : (s.setR (xr r) a).next.r (xr r) = a := by
  rw [r_xr, setR_xr]; simp [MState.next, upd]

theorem r_other (s : MState) {r r' : Ireg} (h : r' ≠ r) (a : BitVec 64) : (s.setR (xr r) a).next.r (xr r') = s.r (xr r') := by
  rw [r_xr, r_xr, setR_xr]
  exact if_neg fun e => h (xr_inj e)

/-- Two instructions, one after the other. -/
theorem Run.two {x y : Inst} {s₁ : MState} (h : exec x s = some s₁) (h' : exec y s₁ = some s') (pc : s₁.pc = s.pc + 4)
    (safe : Safe zones x s) (safe' : Safe zones y s₁) : Run zones [x, y] s.pc s s' :=
  .step 0 (by simp) rfl h safe (.step 1 (by rw [pc]; rfl) rfl h' safe' (.done _))

/-! ## Addresses of symbols -/

theorem sim_loadsymbol {rd : Ireg} {id : Ident} (ok : Linked A rel ge e) (st : Start A zones rs m s)
    (h : lower e s.pc (.Ploadsymbol rd id) = some l) :
    Sim A zones (.Ploadsymbol rd id) l rs s (Expanded.exec rel ge f (.Ploadsymbol rd id) rs m) := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨imm, rfl, hp⟩ := adrp_some hx
  intro rs' m' eq
  cases eq
  refine ⟨(s.setR (xr rd) a).next.next, .two (exec_adrp hp) ?_ ?_ (.quiet rfl) (.quiet rfl), ⟨?_, ?_, st.layout⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exec_addLow, rsp_xr, ← r_xr, r_set, page_low, set_twice]
  · rw [setR_xr]; rfl
  · exact ((st.regs.setR rd (ok.symbol _ _ _ ha)).next).congr (fun _ _ _ => rfl) rfl rfl rfl rfl
  · rw [setR_xr]; exact st.mem
  · simp [write, nextinstr, Asm.set]
  · rw [setR_xr]
    change s.pc + 4 + 4 = s.pc + 8#64
    rw [BitVec.add_assoc]; rfl
  · intro _ _; rw [setR_xr]; rfl
  · intro _ h'
    rw [setR_xr]
    simpa [write, nextinstr, Asm.set, MState.next, setsFlags] using h'
  · intro _ b o h
    exact ⟨o, by simpa [write, nextinstr, Asm.set] using h⟩

/-! ## Floating-point constants -/

theorem Post.before (h : Post A zones i rs₀ s rs' m' s') (pc : rs₀ .PC = rs .PC) (cc : rs₀ (.CR .CC) = rs (.CR .CC))
    (sp : rs₀ .SP = rs .SP) : Post A zones i rs s rs' m' s' :=
  ⟨h.start, by rw [← pc]; exact h.pc, h.next, h.code, by rw [← cc]; exact h.carry, by rw [← sp]; exact h.stack⟩

/-- Constants are where the environment says. -/
def Literals (zones : Zones) (e : Env) (mem : Memory) : Prop :=
  ∀ dbl bits a, e.literal dbl bits = some a → BitVec.ofNat 64 (readBytes mem a (if dbl then 8 else 4)) = bits ∧
    ∀ k, k < (if dbl then 8 else 4) → zones.readable (a + BitVec.ofNat 64 k)

theorem floatLiteral_some {pc : Address} {dbl : Bool} {bits : BitVec 64} {d : Reg} (h : floatLiteral e pc dbl bits d = some l) :
    ∃ a imm lo, e.literal dbl bits = some a ∧
      l = [.adr true imm 16, .memImm (if dbl then .ldrd else .ldrs) lo 16 d] ∧
      page pc + imm.signExtend 64 <<< 12 = page a ∧
      lo.setWidth 64 <<< (if dbl then Access.ldrd else .ldrs).scale = low12 a := by
  simp only [floatLiteral, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, hi, hx, h⟩ := h
  obtain ⟨imm, rfl, hp⟩ := adrp_some hx
  generalize (low12 a >>> (if dbl = true then Access.ldrd else .ldrs).scale).setWidth 12 = lo at h
  generalize (if dbl = true then Access.ldrd else .ldrs) = k at h ⊢
  by_cases c : lo.setWidth 64 <<< k.scale = low12 a
  · rw [if_pos c] at h
    cases h
    exact ⟨a, imm, lo, ha, rfl, hp, c⟩
  · rw [if_neg c] at h
    cases h

theorem Sim.constant {bits : BitVec 64} {dbl : Bool} {rd : Freg} {near : Bool} (st : Start A zones rs m s)
    (lit : Literals zones e s.mem) (size : Expand.byteSize i = if near then 4 else 8)
    (hl : (if near then one (floatImmediate dbl bits (dr rd)) else floatLiteral e s.pc dbl bits (dr rd)) = some l)
    (hv : Rep A v bits) (hs : testsBits i = false → setsFlags i = false) :
    Sim A zones i l rs s (.Next (write (Asm.set rs (.IR .X16) .Vundef) (.FR rd) v) m) := by
  have st' : Start A zones (Asm.set rs (.IR .X16) .Vundef) m s := ⟨st.regs.forget .X16, st.mem, st.layout⟩
  cases near with
  | true =>
    obtain ⟨x, hx, rfl⟩ := one_some hl
    unfold floatImmediate at hx
    dsimp only at hx
    generalize (if dbl = true then bits.extractLsb' 63 1 ++ bits.extractLsb' 48 7
      else bits.extractLsb' 31 1 ++ bits.extractLsb' 19 7) = imm at hx
    by_cases eq : expandImm dbl imm = bits
    · rw [if_pos eq] at hx
      cases hx
      subst eq
      intro rs' m' e
      obtain ⟨s', run, post⟩ := Sim.d (i := i) (x := .floatImm dbl imm (dr rd)) (w := expandImm dbl imm) st' rd rfl size hv rfl
        hs rfl rs' m' e
      exact ⟨s', run, post.before (by simp [Asm.set]) (by simp [Asm.set]) (by simp [Asm.set])⟩
    · rw [if_neg eq] at hx
      cases hx
  | false =>
    simp only [Bool.false_eq_true, if_false] at hl
    obtain ⟨a, imm, lo, ha, rfl, hp, eq⟩ := floatLiteral_some hl
    · obtain ⟨value, readable⟩ := lit _ _ _ ha
      intro rs' m' eq'
      cases eq'
      let s₁ := (s.setR (xr .X16) (page a)).next
      have mem₁ : s₁.mem = s.mem := by simp only [s₁, setR_xr]; rfl
      have value : access (if dbl then .ldrd else .ldrs) a (dr rd) s₁ = s₁.setD (dr rd) bits := by
        cases dbl
        · change s₁.setD (dr rd) (BitVec.ofNat 64 (readBytes s₁.mem a 4)) = _
          rw [mem₁]
          exact congrArg _ value
        · change s₁.setD (dr rd) (BitVec.ofNat 64 (readBytes s₁.mem a 8)) = _
          rw [mem₁]
          exact congrArg _ value
      refine ⟨((s.setR (xr .X16) (page a)).setD (dr rd) bits).next.next, .two (s₁ := s₁) (exec_adrp hp) ?_ ?_ (.quiet rfl) ?_, ⟨?_, ?_, st.layout⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [exec]
        rw [if_pos (by simp [baseOk]), show (16 : Reg) = xr .X16 from rfl, rsp_xr, ← r_xr, r_set, eq, page_low, value]
        rfl
      · simp only [s₁, setR_xr]; rfl
      · have ht : touches (.memImm (if dbl then .ldrd else .ldrs) lo 16 (dr rd)) s₁ =
            [Access.touch (if dbl then .ldrd else .ldrs) a] := by
          simp only [touches]
          rw [show (16 : Reg) = xr .X16 from rfl, rsp_xr, ← r_xr, r_set, eq, page_low]
        refine .load ht (by cases dbl <;> rfl) fun k hk => readable k ?_
        cases dbl <;> exact hk
      · have := (st.regs.setR .X16 (v := .Vundef) (w := page a) trivial).setD rd hv
        exact this.next.congr (fun _ _ _ => rfl) rfl rfl rfl rfl
      · rw [setR_xr]; exact st.mem
      · simp [write, nextinstr, Asm.set]
      · rw [setR_xr, size]
        change s.pc + 4 + 4 = s.pc + 8#64
        rw [BitVec.add_assoc]; rfl
      · intro _ _; rw [setR_xr]; rfl
      · intro h h'
        rw [hs h] at h'
        rw [setR_xr]
        simpa [write, nextinstr, Asm.set, MState.next, MState.setD] using h'
      · intro _ b o h
        exact ⟨o, by simpa [write, nextinstr, Asm.set] using h⟩

theorem sim_fmovimmd {rd : Freg} {x : Float} (lit : Literals zones e s.mem) (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmovimmd rd x) = some l) :
    Sim A zones (.Pfmovimmd rd x) l rs s (Expanded.exec rel ge f (.Pfmovimmd rd x) rs m) :=
  .constant (near := Expand.fmovImmediate64 (Float.to_bits x)) (dbl := true) (bits := Float.to_bits x) st lit rfl h (show Rep A (.Vfloat x) _ from rfl) (fun _ => rfl)

theorem sim_fmovimms {rd : Freg} {x : Float32'} (lit : Literals zones e s.mem) (st : Start A zones rs m s)
    (h : lower e s.pc (.Pfmovimms rd x) = some l) :
    Sim A zones (.Pfmovimms rd x) l rs s (Expanded.exec rel ge f (.Pfmovimms rd x) rs m) :=
  .constant (near := Expand.fmovImmediate32 (Float32'.to_bits x)) (dbl := false)
    (bits := (Float32'.to_bits x).setWidth 64) st lit rfl h (show Rep A (.Vsingle x) _ from low_low _)
    (fun _ => rfl)

/-! ## Jump tables -/

theorem tableEntries_some {pc : Address} {tbl : List Label} {out : List Inst} (h : tableEntries e pc tbl = some out) {n : Nat}
    (hn : tbl[n]? = some lbl) : ∃ imm a, out[n]? = some (.branch false imm) ∧ e.label lbl = some a ∧
      target (pc + BitVec.ofNat 64 (4 * n)) imm = a := by
  induction tbl generalizing pc out n with
  | nil => simp at hn
  | cons k tbl ih =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out', h', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨imm, a, rfl, ha, ht⟩ := branchTo_some hx
    cases n with
    | zero => cases hn; exact ⟨imm, a, rfl, ha, by simpa using ht⟩
    | succ n =>
      obtain ⟨imm, a, h₁, h₂, h₃⟩ := ih h' (by simpa using hn)
      refine ⟨imm, a, by simpa using h₁, h₂, ?_⟩
      rwa [show pc + BitVec.ofNat 64 (4 * (n + 1)) = pc + 4 + BitVec.ofNat 64 (4 * n) by
        rw [BitVec.add_assoc, show 4 * (n + 1) = 4 + 4 * n by omega, BitVec.ofNat_add]; rfl]

theorem nth_some {A : Type} {l : List A} {n : Int} {x : A} (h : list_nth_z l n = some x) : l[n.toNat]? = some x := by
  induction l generalizing n with
  | nil => simp [list_nth_z] at h
  | cons y l ih =>
    simp only [list_nth_z] at h
    split at h
    · cases h; subst n; rfl
    · have := ih h
      have pos : 0 < n := by
        rcases Int.lt_trichotomy n 0 with neg | z | p
        · have : ∀ (l : List A) (n : Int), n < 0 → list_nth_z l n = none := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons z l ih => intro n hn; rw [list_nth_z, if_neg (by omega)]; exact ih _ (by omega)
          rw [this l (n - 1) (by omega)] at h; contradiction
        · contradiction
        · exact p
      rw [show n.toNat = (n - 1).toNat + 1 by omega]
      simpa using this

theorem sim_btbl {r : Ireg} {tbl : List Label} (st : Start A zones rs m s)
    (here : Here A zones img library ge f b o base (.Pbtbl r tbl) rs s)
    (h : lower (img.env f base) s.pc (.Pbtbl r tbl) = some l) :
    Moves A zones ge (.Pbtbl r tbl) l rs s (Expanded.exec rel ge f (.Pbtbl r tbl) rs m) := by
  obtain ⟨entries, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  intro rs' m' eq
  change (match Asm.set rs (.IR .X16) .Vundef (.IR r) with
    | .Vint n => (match list_nth_z tbl (I32.unsigned n) with
      | none => Outcome.Stuck
      | some lbl => goto_label f lbl (Asm.set rs (.IR .X16) .Vundef) m)
    | _ => .Stuck) = _ at eq
  split at eq <;> try contradiction
  rename_i n hn
  split at eq <;> try contradiction
  rename_i lbl hlbl
  have ne : r ≠ .X16 := by rintro rfl; simp [Asm.set] at hn
  have value : (s.r (xr r)).setWidth 32 = n := by
    have := st.regs.ir r
    rw [show rs (.IR r) = .Vint n by simpa [Asm.set, ne] using hn] at this
    exact this
  obtain ⟨imm, a, hx, ha, hj⟩ := tableEntries_some ht (nth_some hlbl)
  rw [show (I32.unsigned n).toNat = n.toNat by simp [I32.unsigned]] at hx hj
  let jump := s.pc + 12 + BitVec.ofNat 64 (4 * n.toNat)
  let s₁ := (s.setR (xr .X16) (s.pc + 12)).next
  let s₂ := (s.setR (xr .X16) jump).next.next
  let s₃ : MState := { s₂ with pc := jump }
  let s₄ : MState := { s₂ with pc := a }
  have e₁ : exec (.adr false 12 16) s = some s₁ := rfl
  have e₂ : exec (.addExt true false false (xr r) 2 2 16 16) s₁ = some s₂ := by
    simp only [exec, show ¬4 < (2 : BitVec 3).toNat by decide, if_false, Bool.false_eq_true, show (16 : Reg) = xr .X16 from rfl,
      setRsp_xr, rsp_xr, ← r_xr, addSub_value, sized, if_true]
    rw [r_set, r_other s ne, extendReg]
    simp only [show ¬(2 : BitVec 3) = 0 by decide, show ¬(2 : BitVec 3) = 1 by decide, if_false, if_true, value]
    rw [show s.pc + 12 + n.setWidth 64 <<< (2 : BitVec 3).toNat = jump from ?_, set_twice]
    change _ = s.pc + 12 + _
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have e₃ : exec (.jump .br 16) s₂ = some s₃ := by
    have : s₂.r (xr .X16) = jump := by
      change (s.setR (xr .X16) jump).next.r _ = _
      exact r_set ..
    simp only [exec, show (16 : Reg) = xr .X16 from rfl, this]; rfl
  have e₄ : exec (.branch false imm) s₃ = some s₄ := by
    have : target jump imm = a := hj
    simp only [exec, Bool.false_eq_true, if_false]
    rw [show target s₃.pc imm = a from this]
  have mem₁ : s₁.mem = s.mem := by simp only [s₁, setR_xr]; rfl
  have mem₂ : s₂.mem = s.mem := by simp only [s₂, setR_xr]; rfl
  obtain ⟨rfl, ⟨v, rfl⟩, pc⟩ := here.goto (s' := s₄) ha (rs₀ := Asm.set rs (.IR .X16) .Vundef) (by simpa [Asm.set] using here.pc) rfl eq
  refine ⟨s₄, ?_, ⟨?_, ?_, st.layout⟩, fun _ _ => by rw [← mem₂], pc, ?_⟩
  · refine .inl ⟨_, s₁, rfl, e₁, .quiet rfl, ?_⟩
    refine .step 1 ?_ rfl e₂ (.quiet rfl)
      (.step 2 ?_ rfl e₃ (.quiet rfl) (.step (3 + n.toNat) ?_ ?_ e₄ (.quiet rfl) (.done _)))
    · simp only [s₁, setR_xr]; rfl
    · simp only [s₂, setR_xr]
      change s.pc + 4 + 4 = s.pc + 8#64
      rw [BitVec.add_assoc]; rfl
    · change s.pc + 12 + _ = _
      rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
    · rw [show 3 + n.toNat = n.toNat + 3 by omega]
      exact hx
  · have := (st.regs.setR .X16 (v := .Vundef) (w := jump) trivial).setPC v
    exact this.congr (fun _ _ _ => rfl) rfl rfl rfl rfl
  · rw [show s₄.mem = s.mem from mem₂]; exact st.mem
  · exact fun _ b o h => ⟨o, by simpa [Asm.set] using h⟩

end LCC.AArch64.Machine
