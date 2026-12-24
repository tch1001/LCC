/- Floating-point instructions, and constants that follow the code that loads
   them. -/
import LCC.ARM.Machine.Copies

namespace LCC.ARM.A32
open Asm Preg
open Expanded (Regs)

variable {A : Place} {Z : Zones} {cfg : Config} {rs rs' : Regset} {r r' : Regs} {m m' : Mem} {s s' s₁ s₂ : MState}
  {v v₁ v₂ : Val} {w w₁ w₂ : BitVec 32} {d d₁ d₂ : BitVec 64} {i : Instruction} {t : Target} {l : List Item} {e : Env} {ge : Symbols} {fn : Function} {st' : Expanded.State}

/-! ## Values -/

theorem RepD.dbl {x : Float} (h : RepD A (.Vfloat x) d) : dbl d = x := by
  rw [show d = _ from h, A32.dbl, Float.of_to_bits]

theorem Rep.sgl {x : Float32'} (h : Rep A (.Vsingle x) w) : sgl w = x := by
  rw [show w = _ from h, A32.sgl, Float32'.of_to_bits]

theorem RepD.op2 {op : Fp2} {g : Val → Val → Val} {h : Float → Float → Float} (h₁ : RepD A v₁ d₁) (h₂ : RepD A v₂ d₂)
    (def' : ∀ x y, g (.Vfloat x) (.Vfloat y) = .Vfloat (h x y)) (undef : ∀ v₁ v₂, g v₁ v₂ = .Vundef ∨ ∃ x y, v₁ = .Vfloat x ∧ v₂ = .Vfloat y)
    (op' : ∀ a b, fp2Double t op a b = Float.to_bits (h (A32.dbl a) (A32.dbl b))) : RepD A (g v₁ v₂) (fp2Double t op d₁ d₂) := by
  rcases undef v₁ v₂ with u | ⟨x, y, rfl, rfl⟩
  · rw [u]; trivial
  · rw [def', op', h₁.dbl, h₂.dbl]; rfl

theorem Rep.op2 {op : Fp2} {g : Val → Val → Val} {h : Float32' → Float32' → Float32'} (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂)
    (def' : ∀ x y, g (.Vsingle x) (.Vsingle y) = .Vsingle (h x y)) (undef : ∀ v₁ v₂, g v₁ v₂ = .Vundef ∨ ∃ x y, v₁ = .Vsingle x ∧ v₂ = .Vsingle y)
    (op' : ∀ a b, fp2Single t op a b = Float32'.to_bits (h (A32.sgl a) (A32.sgl b))) : Rep A (g v₁ v₂) (fp2Single t op w₁ w₂) := by
  rcases undef v₁ v₂ with u | ⟨x, y, rfl, rfl⟩
  · rw [u]; trivial
  · rw [def', op', h₁.sgl, h₂.sgl]; rfl

/-! ## One word with a result in a D or S register -/

theorem setD_fits {x : Inst} {f : Freg} (st : Start A Z r m s) (hw : words i = 1) (hl : l = [always x])
    (he : exec t x s = some (s.setD (fnum f) d).next) (hv : RepD A v d) (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.FR f) v)), m⟩ :=
  .reg st hl hw he rfl rfl (st.regs.core.setD f hv) hr

theorem setS_fits {x : Inst} {f : Freg} (st : Start A Z r m s) (hw : words i = 1) (hl : l = [always x])
    (he : exec t x s = some (s.setS (fnum f) w).next) (hv : Rep A v w) (hn : Narrow v)
    (hr : Reads Z x s := by exact .none rfl) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.FR f) v)), m⟩ :=
  .reg st hl hw he rfl rfl (st.regs.core.setS f hv hn) hr

/-! ## Two words -/

/-- The first word prepares a register, the second works on it. -/
theorem Fits.regs2 {x y : Inst} (st : Start A Z r m s) (hl : l = [always x, always y]) (hw : words i = 2)
    (hx : exec t x s = some s₁.next) (hy : exec t y s₁.next = some s₂.next) (m₁ : s₁.mem = s.mem) (m₂ : s₂.mem = s.mem)
    (p₁ : s₁.pc = s.pc) (p₂ : s₂.pc = s.pc + 4) (hc : Core A rs s₂)
    (hr : Reads Z x s := by exact .none rfl) (hr' : Reads Z y s₁.next := by exact .none rfl) : Fits A Z t i l s ⟨.of (nextinstr rs), m⟩ := by
  subst hl
  refine ⟨_, .two (perform_always hx) (perform_always hy) rfl rfl (by decide) (by decide) (by rw [next_pc, p₁])
    ⟨fun x _ => congrFun m₁ x, hr⟩ ⟨fun x _ => congrFun (m₂.trans m₁.symm) x, hr'⟩, ⟨hc.next.of, ?_, st.layout⟩, ?_⟩
  · exact (show s₂.mem = s.mem from m₂) ▸ st.mem
  · rw [hw, next_pc, p₂, BitVec.add_assoc]; rfl

theorem setD_twice (s : MState) (n : Reg) (a b : BitVec 64) : (s.setD n a).setD n b = s.setD n b := by
  simp only [MState.setD]
  congr 1
  funext k
  simp only [upd]
  split <;> rfl

theorem setD_at (s : MState) (n : Reg) (a : BitVec 64) : (s.setD n a).d n = a := by simp [MState.setD, upd]

/-- Integer to floating point: a word is moved into the register and
    converted there. -/
theorem convert_in {op : Fp1} {double : Bool} {f : Freg} {a : Ireg} (st : Start A Z r m s) (hw : words i = 2)
    (hl : l = [always (.core false (snum (f,false)) (num a)), always (.fp1 op double (fnum f) (fnum f))])
    (hop : ∀ s : MState, fp1 t op double (fnum f) (fnum f) s = s.setD (fnum f) d ∧ s.d (fnum f) = d₁ ∨ s.d (fnum f) ≠ d₁)
    (hd : d₁ = join (high (s.d (fnum f))) (s.x (num a))) (hv : RepD A v d) :
    Fits A Z t i l s ⟨.of (nextinstr (set r.rs (.FR f) v)), m⟩ := by
  have h₁ : s.putS (snum (f,false)) (s.x (num a)) = s.setD (fnum f) d₁ := by rw [putS_eq, hd]; rfl
  refine .regs2 (s₁ := s.setD (fnum f) d₁) (s₂ := s.next.setD (fnum f) d) st hl hw (by simp [exec, h₁]) ?_ rfl rfl rfl rfl (st.regs.core.next.setD f hv |>.congr ?_ rfl rfl rfl)
  · rcases hop (s.setD (fnum f) d₁).next with ⟨h, -⟩ | h
    · simp only [exec, h]
      congr 1
      exact congrArg MState.next (setD_twice s.next (fnum f) d₁ d)
    · exact absurd (setD_at s (fnum f) d₁) h
  · intro q hq; simp [nextinstr, Asm.set, hq]

/-- Floating point to integer, by way of S12. -/
theorem convert_out {op : Fp1} {double : Bool} {f : Freg} {a : Ireg} (st : Start A Z r m s) (hw : words i = 2)
    (hl : l = [always (.fp1 op double 6 (fnum f)), always (.core true (snum (.FR6,false)) (num a))])
    (hop : fp1 t op double 6 (fnum f) s = s.setS 6 w) (hv : Rep A v w) :
    Fits A Z t i l s ⟨.of (nextinstr (set (set r.rs (.FR .FR6) .Vundef) (.IR a) v)), m⟩ := by
  have core : Core A (set r.rs (.FR .FR6) .Vundef) (s.setS (fnum .FR6) w) := st.regs.core.setD .FR6 trivial
  refine .regs2 (s₁ := s.setS (fnum .FR6) w) (s₂ := (s.setS (fnum .FR6) w).next.setR (num a) w) st hl hw (by simp only [exec, hop]; rfl) ?_ rfl rfl rfl rfl
    (core.next.setR a hv |>.congr ?_ rfl rfl rfl)
  · have : (s.setS (fnum .FR6) w).next.getS (snum (.FR6,false)) = w := by
      rw [getS_eq]
      exact (congrArg low (setD_at s (fnum .FR6) _)).trans (low_join _ _)
    simp [exec, this]
  · intro q hq; simp [nextinstr, Asm.set, hq]

theorem Rep.converted (o : Option Int32) (x : Int32) : Rep A (Val.maketotal (o.map Vint)) (o.getD x) := by
  cases o
  · trivial
  · rfl

/-! ## Comparisons -/

theorem compare_fits {x : Inst} {fl : Flags} (st : Start A Z r m s) (hw : words i = 2) (hl : l = [always x, always .fflags])
    (hx : exec t x s = some ({ s with fflags := fl } : MState).next)
    (keep : ∀ q, (∀ c, q ≠ .CR c) → rs' q = r.rs q) (hf : Match rs' fl)
    (hr : Reads Z x s := by exact .none rfl) : Fits A Z t i l s ⟨.of (nextinstr rs'), m⟩ :=
  .regs2 (s₁ := { s with fflags := fl }) (s₂ := ({ s with fflags := fl, flags := fl } : MState).next) st hl hw hx rfl rfl rfl rfl rfl
    ((st.regs.core.reflag keep hf).congr (fun _ _ => rfl) rfl rfl rfl) hr

theorem compare_double_flags (h₁ : RepD A v₁ d₁) (h₂ : RepD A v₂ d₂) :
    Match (compare_float rs v₁ v₂) (compareFlags (Float.compare (dbl d₁) (dbl d₂))) := by
  unfold compare_float
  split
  · rw [h₁.dbl, h₂.dbl]; exact compared rs _
  · exact .undef _ _

theorem compare_single_flags (h₁ : Rep A v₁ w₁) (h₂ : Rep A v₂ w₂) :
    Match (compare_float32 rs v₁ v₂) (compareFlags (Float32'.compare (sgl w₁) (sgl w₂))) := by
  unfold compare_float32
  split
  · rw [h₁.sgl, h₂.sgl]; exact compared rs _
  · exact .undef _ _

/-! ## Constants in the code -/

/-- The words of `l` are stored from address `pc` on. -/
def Holds (mem : Memory) (pc : Address) (l : List Item) : Prop :=
  ∀ k x, l[k]? = some x → BitVec.ofNat 32 (readBytes mem (pc + BitVec.ofNat 32 (4 * k)) 4) = x.word

theorem read_halves (mem : Memory) (a : Address) : BitVec.ofNat 64 (readBytes mem a 8) =
    join (BitVec.ofNat 32 (readBytes mem (a + 4) 4)) (BitVec.ofNat 32 (readBytes mem a 4)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [join, BitVec.getLsbD_append, BitVec.getLsbD_ofNat, readBytes_testBit]
  split
  · rename_i h
    simp only [hi, h, show i < 8 * 8 by omega, show i < 8 * 4 by omega]
  · rename_i h
    simp only [hi, show i < 8 * 8 by omega, show i - 32 < 8 * 4 by omega, show i - 32 < 32 by omega, decide_true, Bool.true_and]
    rw [show (i - 32) % 8 = i % 8 by omega, show a + 4 + BitVec.ofNat 32 ((i - 32) / 8) = a + BitVec.ofNat 32 (i / 8) by
      rw [show i / 8 = 4 + (i - 32) / 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl]

theorem low_high_bits (b : BitVec 64) : join (high b) (low b) = b := join_halves b

theorem aligned_add {a : Address} (h : a.toNat % 4 = 0) (k : Nat) : aligned (a + BitVec.ofNat 32 (4 * k)) 4 = true := by
  simp only [aligned, beq_iff_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A load relative to the program counter and a jump over the constant. -/
theorem constant_fits {x : Inst} {k : BitVec 24} {rest : List Item} {n : Nat} (st : Start A Z r m s)
    (hl : l = always x :: always (.branch false k) :: rest) (hw : words i = n)
    (hx : exec t x s = some s₁.next) (m₁ : s₁.mem = s.mem) (p₁ : s₁.pc = s.pc)
    (hk : (12 : BitVec 32) + k.signExtend 32 <<< 2 = BitVec.ofNat 32 (4 * n)) (hc : Core A rs s₁) (hr : Reads Z x s) :
    Fits A Z t i l s ⟨.of (nextinstr rs), m⟩ := by
  subst hl
  refine ⟨{ s₁.next with pc := s₁.next.pc + 8 + k.signExtend 32 <<< 2 }, .two (perform_always hx) (perform_always rfl) rfl rfl (by decide) (by decide)
    (by rw [next_pc, p₁]) ⟨fun x _ => congrFun m₁ x, hr⟩ ⟨fun _ _ => rfl, .none rfl⟩, ⟨?_, ?_, st.layout⟩, ?_⟩
  · exact (Core.congr (rs' := nextinstr rs) (s' := { s₁.next with pc := s₁.next.pc + 8 + k.signExtend 32 <<< 2 }) hc
      (fun q hq => by simp [nextinstr, Asm.set, hq]) rfl rfl rfl).of
  · exact (show s₁.mem = s.mem from m₁) ▸ st.mem
  · change s₁.pc + 4 + 8 + _ = _
    rw [p₁, hw, ← hk]
    simp only [BitVec.add_assoc]
    congr 1
    rw [← BitVec.add_assoc]; rfl

/-- A constant at the next word but one, as an instruction refers to it. -/
theorem constant_read {x : Inst} {n : Nat} (hl : loads x s = some (s.r 15 + 0, n))
    (text : ∀ k < 4 * l.length, Z.readable (s.pc + BitVec.ofNat 32 k)) (fits : 8 + n ≤ 4 * l.length) : Reads Z x s := by
  refine .of (a := s.pc + 8) (n := n) (hl.trans (by simp [MState.r])) fun k hk => ?_
  have := text (8 + k) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- Symbols have the addresses that the code uses. -/
def Linked (A : Place) (ge : Symbols) (e : Env) : Prop := ∀ id b a, ge id = some b → e.symbol id = some a → A b = some a

/-! ## All instructions -/

def floating : Instruction → Bool
  | .Pfabsd .. | .Pfnegd .. | .Pfaddd .. | .Pfdivd .. | .Pfmuld .. | .Pfsubd .. | .Pflid .. | .Pfcmpd .. | .Pfcmpzd .. | .Pfsitod ..
  | .Pfuitod .. | .Pftosizd .. | .Pftouizd .. | .Pfabss .. | .Pfnegs .. | .Pfadds .. | .Pfdivs .. | .Pfmuls .. | .Pfsubs .. | .Pflis ..
  | .Pfcmps .. | .Pfcmpzs .. | .Pfsitos .. | .Pfuitos .. | .Pftosizs .. | .Pftouizs .. | .Pfcvtsd .. | .Pfcvtds .. | .Pfsqrt ..
  | .Pfmovite .. | .Ploadsymbol .. => true
  | _ => false

theorem floating_step (st : Start A Z r m s) (hi : floating i = true) (hl : lower e s.pc i = some l)
    (pc : s.pc.toNat % 4 = 0) (code : Holds s.mem s.pc l) (text : ∀ k < 4 * l.length, Z.readable (s.pc + BitVec.ofNat 32 k)) (ok : Linked A ge e)
    (h : Expanded.exec cfg ge fn i ⟨r,m⟩ = some st') : Fits A Z cfg.target i l s st' := by
  have core := st.regs.core
  cases i <;> first | contradiction | skip
  case Pfabsd f a =>
    obtain rfl := Option.some.inj h
    refine setD_fits st rfl (Option.some.inj hl).symm rfl ?_
    have := core.d a
    generalize r.rs (.FR a) = v at this
    values
    simp only [this.dbl]; rfl
  case Pfnegd f a =>
    obtain rfl := Option.some.inj h
    refine setD_fits st rfl (Option.some.inj hl).symm rfl ?_
    have := core.d a
    generalize r.rs (.FR a) = v at this
    values
    simp only [this.dbl]; rfl
  case Pfsqrt f a =>
    obtain rfl := Option.some.inj h
    refine setD_fits st rfl (Option.some.inj hl).symm rfl ?_
    have := core.d a
    change RepD A (match r.rs (.FR a) with | .Vfloat x => .Vfloat (Target.fp64.sqrt cfg.target x) | _ => .Vundef) _
    generalize r.rs (.FR a) = v at this
    values
    simp only [this.dbl]; rfl
  case Pfaddd f a b =>
    obtain rfl := Option.some.inj h
    exact setD_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a) (core.d b) (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
  case Pfsubd f a b =>
    obtain rfl := Option.some.inj h
    exact setD_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a) (core.d b) (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
  case Pfmuld f a b =>
    obtain rfl := Option.some.inj h
    exact setD_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a) (core.d b) (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
  case Pfdivd f a b =>
    obtain rfl := Option.some.inj h
    exact setD_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a) (core.d b) (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
  case Pfadds f a b =>
    obtain rfl := Option.some.inj h
    exact setS_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a).low (core.d b).low (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
      (by cases r.rs (.FR a) <;> cases r.rs (.FR b) <;> trivial)
  case Pfsubs f a b =>
    obtain rfl := Option.some.inj h
    exact setS_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a).low (core.d b).low (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
      (by cases r.rs (.FR a) <;> cases r.rs (.FR b) <;> trivial)
  case Pfmuls f a b =>
    obtain rfl := Option.some.inj h
    exact setS_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a).low (core.d b).low (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
      (by cases r.rs (.FR a) <;> cases r.rs (.FR b) <;> trivial)
  case Pfdivs f a b =>
    obtain rfl := Option.some.inj h
    exact setS_fits st rfl (Option.some.inj hl).symm rfl (.op2 (core.d a).low (core.d b).low (fun _ _ => rfl)
      (fun v₁ v₂ => by cases v₁ <;> cases v₂ <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩) (fun _ _ => rfl))
      (by cases r.rs (.FR a) <;> cases r.rs (.FR b) <;> trivial)
  case Pfabss f a =>
    obtain rfl := Option.some.inj h
    refine setS_fits st rfl (Option.some.inj hl).symm rfl ?_ (by cases r.rs (.FR a) <;> trivial)
    have := (core.d a).low
    generalize r.rs (.FR a) = v at this
    values
    simp only [this.sgl]; rfl
  case Pfnegs f a =>
    obtain rfl := Option.some.inj h
    refine setS_fits st rfl (Option.some.inj hl).symm rfl ?_ (by cases r.rs (.FR a) <;> trivial)
    have := (core.d a).low
    generalize r.rs (.FR a) = v at this
    values
    simp only [this.sgl]; rfl
  case Pfcvtsd f a =>
    obtain rfl := Option.some.inj h
    refine setS_fits st rfl (Option.some.inj hl).symm rfl ?_ (by cases r.rs (.FR a) <;> trivial)
    have := core.d a
    generalize r.rs (.FR a) = v at this
    values
    simp only [this.dbl]; rfl
  case Pfcvtds f a =>
    obtain rfl := Option.some.inj h
    refine setD_fits st rfl (Option.some.inj hl).symm rfl ?_
    have := (core.d a).low
    generalize r.rs (.FR a) = v at this
    values
    simp only [this.sgl]; rfl
  case Pfcmpd a b =>
    obtain rfl := Option.some.inj h
    exact compare_fits st rfl (Option.some.inj hl).symm rfl compare_float_keeps (compare_double_flags (core.d a) (core.d b))
  case Pfcmpzd a =>
    obtain rfl := Option.some.inj h
    refine compare_fits (fl := compareFlags (Float.compare (dbl (s.d (fnum a))) Float.zero)) st rfl (Option.some.inj hl).symm rfl compare_float_keeps ?_
    have := compare_double_flags (rs := r.rs) (core.d a) (show RepD A (.Vfloat Float.zero) (Float.to_bits Float.zero) from rfl)
    rwa [show dbl (Float.to_bits Float.zero) = Float.zero from Float.of_to_bits _] at this
  case Pfcmps a b =>
    obtain rfl := Option.some.inj h
    exact compare_fits st rfl (Option.some.inj hl).symm rfl compare_float32_keeps (compare_single_flags (core.d a).low (core.d b).low)
  case Pfcmpzs a =>
    obtain rfl := Option.some.inj h
    refine compare_fits (fl := compareFlags (Float32'.compare (sgl (low (s.d (fnum a)))) Float32'.zero)) st rfl (Option.some.inj hl).symm rfl compare_float32_keeps ?_
    have := compare_single_flags (rs := r.rs) (core.d a).low (show Rep A (.Vsingle Float32'.zero) (Float32'.to_bits Float32'.zero) from rfl)
    rwa [show sgl (Float32'.to_bits Float32'.zero) = Float32'.zero from Float32'.of_to_bits _] at this
  case Pfsitod f a =>
    obtain rfl := Option.some.inj h
    refine convert_in (d := Float.to_bits (Float.of_int (s.x (num a)))) st rfl (Option.some.inj hl).symm ?_ rfl ?_
    · intro s'
      by_cases e : s'.d (fnum f) = join (high (s.d (fnum f))) (s.x (num a))
      · exact .inl ⟨by simp only [fp1, e, low_join, if_true], e⟩
      · exact .inr e
    · have := core.x a
      generalize r.rs (.IR a) = v at this
      values
      rw [show s.x (num a) = _ from this]; rfl
  case Pfuitod f a =>
    obtain rfl := Option.some.inj h
    refine convert_in (d := Float.to_bits (Float.of_intu (s.x (num a)))) st rfl (Option.some.inj hl).symm ?_ rfl ?_
    · intro s'
      by_cases e : s'.d (fnum f) = join (high (s.d (fnum f))) (s.x (num a))
      · exact .inl ⟨by simp only [fp1, e, low_join, if_true], e⟩
      · exact .inr e
    · have := core.x a
      generalize r.rs (.IR a) = v at this
      values
      rw [show s.x (num a) = _ from this]; rfl
  case Pfsitos f a =>
    obtain rfl := Option.some.inj h
    refine convert_in (d := join (high (s.d (fnum f))) (Float32'.to_bits (Float32'.of_int (s.x (num a))))) st rfl (Option.some.inj hl).symm ?_ rfl ?_
    · intro s'
      by_cases e : s'.d (fnum f) = join (high (s.d (fnum f))) (s.x (num a))
      · exact .inl ⟨by simp only [fp1, e, low_join, high_join, MState.setS, Bool.false_eq_true, if_false], e⟩
      · exact .inr e
    · have := core.x a
      generalize r.rs (.IR a) = v at this
      values
      rw [show s.x (num a) = _ from this]; exact Rep.narrow (v := .Vsingle _) (by rw [low_join]; rfl) trivial
  case Pfuitos f a =>
    obtain rfl := Option.some.inj h
    refine convert_in (d := join (high (s.d (fnum f))) (Float32'.to_bits (Float32'.of_intu (s.x (num a))))) st rfl (Option.some.inj hl).symm ?_ rfl ?_
    · intro s'
      by_cases e : s'.d (fnum f) = join (high (s.d (fnum f))) (s.x (num a))
      · exact .inl ⟨by simp only [fp1, e, low_join, high_join, MState.setS, Bool.false_eq_true, if_false], e⟩
      · exact .inr e
    · have := core.x a
      generalize r.rs (.IR a) = v at this
      values
      rw [show s.x (num a) = _ from this]; exact Rep.narrow (v := .Vsingle _) (by rw [low_join]; rfl) trivial
  case Pftosizd a f =>
    obtain rfl := Option.some.inj h
    refine convert_out st rfl (Option.some.inj hl).symm rfl ?_
    have := core.d f
    generalize r.rs (.FR f) = v at this
    values
    simp only [if_true, intOfDouble, this.dbl]
    exact .converted _ _
  case Pftouizd a f =>
    obtain rfl := Option.some.inj h
    refine convert_out st rfl (Option.some.inj hl).symm rfl ?_
    have := core.d f
    generalize r.rs (.FR f) = v at this
    values
    simp only [if_true, intOfDouble, this.dbl]
    exact .converted _ _
  case Pftosizs a f =>
    obtain rfl := Option.some.inj h
    refine convert_out st rfl (Option.some.inj hl).symm rfl ?_
    have := (core.d f).low
    generalize r.rs (.FR f) = v at this
    values
    simp only [Bool.false_eq_true, if_false, intOfSingle, this.sgl]
    exact .converted _ _
  case Pftouizs a f =>
    obtain rfl := Option.some.inj h
    refine convert_out st rfl (Option.some.inj hl).symm rfl ?_
    have := (core.d f).low
    generalize r.rs (.FR f) = v at this
    values
    simp only [Bool.false_eq_true, if_false, if_true, intOfSingle, this.sgl]
    exact .converted _ _
  case Pflid f x =>
    obtain rfl := Option.some.inj h
    cases hl
    refine constant_fits (n := 4) (s₁ := s.setD (fnum f) (Float.to_bits x)) st rfl rfl ?_ rfl rfl (by decide) ((core.forgetR _).setD f rfl) (constant_read rfl text (Nat.le_refl _))
    have h₂ := code 2 _ rfl
    have h₃ := code 3 _ rfl
    have at' : s.r 15 + (0 : BitVec 8).setWidth 32 <<< 2 = s.pc + 8 := by simp [MState.r]
    have al : aligned (s.pc + 8) 4 = true := aligned_add pc 2
    simp only [exec, if_true, at', al, Bool.true_eq_false, if_false]
    rw [read_halves, show s.pc + 8 + 4 = s.pc + BitVec.ofNat 32 (4 * 3) by rw [BitVec.add_assoc]; rfl, h₃,
      show s.pc + 8 = s.pc + BitVec.ofNat 32 (4 * 2) from rfl, h₂]
    simp only [Item.word, join_halves]
  case Pflis f x =>
    obtain rfl := Option.some.inj h
    cases hl
    refine constant_fits (n := 3) (s₁ := s.setS (fnum f) (Float32'.to_bits x)) st rfl rfl ?_ rfl rfl (by decide) (core.setS f rfl trivial) (constant_read rfl text (Nat.le_refl _))
    have h₂ := code 2 _ rfl
    have at' : s.r 15 + (0 : BitVec 8).setWidth 32 <<< 2 = s.pc + 8 := by simp [MState.r]
    have al : aligned (s.pc + 8) 4 = true := aligned_add pc 2
    simp only [exec, if_true, at', al, Bool.true_eq_false, if_false, Bool.false_eq_true]
    rw [show s.pc + 8 = s.pc + BitVec.ofNat 32 (4 * 2) from rfl, h₂]
    rfl
  case Ploadsymbol d id ofs =>
    obtain rfl := Option.some.inj h
    obtain ⟨a, ha, hl⟩ := Option.bind_eq_some_iff.mp hl
    cases hl
    refine constant_fits (n := 3) (s₁ := s.setR (num d) (a + ofs)) st rfl rfl ?_ rfl rfl (by decide) (core.setR d ?_) (constant_read rfl text (Nat.le_refl _))
    · have h₂ := code 2 _ rfl
      have at' : s.r 15 + (0 : BitVec 12).setWidth 32 = s.pc + 8 := by simp [MState.r]
      have al : aligned (s.pc + 8) 4 = true := aligned_add pc 2
      simp only [exec, transfer, indexed, if_true, at', al, Bool.true_eq_false, or_false, Option.bind_eq_bind, Option.bind_some,
        num_ne, ne_eq, not_true, false_and, if_false, Bool.false_eq_true]
      rw [show s.pc + 8 = s.pc + BitVec.ofNat 32 (4 * 2) from rfl, h₂]
      rfl
    · unfold symbol_address
      split
      · exact ⟨a, ok _ _ _ (by assumption) ha, rfl⟩
      · trivial
  case Pfmovite c f a b =>
    obtain rfl := Option.some.inj h
    cases hl
    obtain ⟨run, pc', mem⟩ := either (t := cfg.target) (Z := Z) (i := .Pfmovite c f a b) (c := c) (s := s)
      (x := .fmovd (fnum f) (fnum a)) (y := .fmovd (fnum f) (fnum b))
      (s₁ := (s.setD (fnum f) (s.d (fnum a))).next) (s₂ := (s.next.setD (fnum f) (s.d (fnum b))).next) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨_, run, ⟨?_, ?_, st.layout⟩, pc'⟩
    · have value : RepD A (ite_val (eval_testcond c r.rs) (r.rs (.FR a)) (r.rs (.FR b)))
          (if holds (condition c) s.flags then s.d (fnum a) else s.d (fnum b)) := by
        cases e : eval_testcond c r.rs with
        | none => trivial
        | some x =>
          rw [(core.flags.cond e).1]
          cases x
          · exact core.d b
          · exact core.d a
      exact ((core.setD f value).congr (fun q hq => by simp [nextinstr, Asm.set, hq]) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)).of
    · rw [mem]; exact st.mem

end LCC.ARM.A32
