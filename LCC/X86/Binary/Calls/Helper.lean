/- Conversions between floating-point numbers and unsigned 64-bit integers.
   The compiler calls functions of its library for them, which are written in
   assembly language and linked into the image. Here the bytes of these
   functions are run on the machine and return what CompCert's builtin
   functions say. The arithmetic is that of `LCC.Runtime.X86`. -/
import LCC.X86.Binary.Calls.Environment
import LCC.Runtime.Conversions

namespace LCC.Binary.Calls

open Asm AsmexpandProof
open LCC.Runtime.X86 (highBit halfOdd utod utof dtou floatBias intBias)

/-- What a function of the library leaves. Memory is not written. -/
structure Left (s t : State) : Prop where
  rip : t.rip = BitVec.ofNat 64 (read s.mem (s.regs rsp).toNat 8)
  sp : t.regs rsp = s.regs rsp + 8
  kept : ∀ r ∈ callee, t.regs r = s.regs r
  mem : t.mem = s.mem

private theorem same (g : Reg → Word) (r : Reg) (v : Word) : set g r v r = v := if_pos rfl

private theorem other {g : Reg → Word} {r r' : Reg} (v : Word) (h : r' ≠ r) : set g r v r' = g r' := if_neg h

/-- After RET, if only registers of the caller changed. -/
private theorem left_ret {s : State} {R : Reg → Word} {flags : Flags} {xmm : Reg → Word}
    (hR : ∀ r ∈ rsp :: callee, R r = s.regs r) :
    Left s ⟨BitVec.ofNat 64 (read s.mem (R rsp).toNat 8),set R rsp (R rsp + 8),flags,s.mem,xmm⟩ := by
  have h := hR rsp (.head _)
  refine ⟨?_,?_,fun r hr => ?_,?_⟩
  · dsimp only; rw [h]
  · dsimp only; rw [same, h]
  · have : r ≠ rsp := by revert r; decide
    exact (other _ this).trans (hR r (.tail _ hr))
  · dsimp only

section Run
variable {E : Env} {f : Fn} {mm : Machine.Mem} (hold : Machine.Holds mm (E.bias + f.addr) f.body)
  (range : E.bias + f.addr + f.body.length ≤ 2^64)
include hold range

/-- One instruction. The stack pointer keeps its value until the return. -/
private theorem leaf {pc next : Nat} {i : Instruction} (hi : f.fetch pc = some i) {choices : Nat → Flags}
    {R R' : Reg → Word} {F F' : Flags} {X X' : Reg → Word}
    (go : R rsp ≠ BitVec.ofNat 64 (E.w.top + 8))
    (he : i.op.exec (E.at f (pc + i.size)) (choices 0) ⟨E.at f pc,R,F,mm,X⟩ = some ⟨E.at f next,R',F',mm,X'⟩) {pcs : List Nat} {u}
    (rest : Steps E.Stop (fun i => choices (i+1)) ⟨E.at f next,R',F',mm,X'⟩ (pcs.map fun p : Nat => E.at f p) u) :
    Steps E.Stop choices ⟨E.at f pc,R,F,mm,X⟩ ((pc :: pcs).map fun p : Nat => E.at f p) u :=
  Steps.cons (choices := choices) (s := ⟨E.at f pc,R,F,mm,X⟩) go ((Env.fetched hold range hi (choices 0) rfl rfl).trans he) rest

private theorem leaf_ret {pc : Nat} {n : Nat} (hi : f.fetch pc = some ⟨n,.ret⟩) {choices : Nat → Flags}
    {R : Reg → Word} {F : Flags} {X : Reg → Word} (go : R rsp ≠ BitVec.ofNat 64 (E.w.top + 8)) :
    Steps E.Stop choices ⟨E.at f pc,R,F,mm,X⟩ ([pc].map fun p : Nat => E.at f p)
      ⟨BitVec.ofNat 64 (read mm (R rsp).toNat 8),set R rsp (R rsp + 8),F,mm,X⟩ :=
  Steps.cons (choices := choices) (s := ⟨E.at f pc,R,F,mm,X⟩) go ((Env.fetched hold range hi (choices 0) rfl rfl).trans rfl) .nil

theorem unsigned_run {double : Bool} (code : ∀ l ∈ (if double then Helper.utod else .utof).code, f.fetch l.1 = some l.2)
    {s : State} (hm : s.mem = mm) (hr : s.rip = E.at f (0 : Nat)) (go : ¬ E.Stop s) (choices : Nat → Flags) :
    ∃ t, Steps E.Stop choices s ((if (s.regs 7).msb then [0,3,15,18,21,25,28,32,37,41] else [0,3,5,9,14]).map
      fun p : Nat => E.at f p) t ∧ Left s t ∧
      (if double then t.xmm 0 = Float.to_bits (utod (s.regs 7)) else low (t.xmm 0) = Float32'.to_bits (utof (s.regs 7))) := by
  obtain ⟨rip,R,F,mem,X⟩ := s
  dsimp only at hm hr
  subst hm hr
  have go : R rsp ≠ BitVec.ofNat 64 (E.w.top + 8) := go
  dsimp only
  let x := R 7
  have code : ∀ l ∈ [((0 : Nat),(⟨3,.alu true .test 7 (.reg 7)⟩ : Instruction)),(3,⟨2,.jmp (some 8) 10⟩),
      (5,⟨4,.vector (.xor 0 0)⟩),(9,⟨5,.vector (.ofInt double true 0 7)⟩),(14,⟨1,.ret⟩),
      (15,⟨3,.mov true 0 7⟩),(18,⟨3,.shift true .shr 0 (.imm 1)⟩),(21,⟨4,.alu true .and 7 (.imm 1)⟩),
      (25,⟨3,.alu true .or 0 (.reg 7)⟩),(28,⟨4,.vector (.xor 0 0)⟩),(32,⟨5,.vector (.ofInt double true 0 0)⟩),
      (37,⟨4,.vector (.arith double .add 0 0)⟩),(41,⟨1,.ret⟩)], f.fetch l.1 = some l.2 := by
    cases double <;> exact code
  simp only [List.forall_mem_cons] at code
  obtain ⟨c0,c3,c5,c9,c14,c15,c18,c21,c25,c28,c32,c37,c41,_⟩ := code
  let F1 := settle (logicFlags (x &&& x)) (choices 0)
  have sign : holds F1 8 = x.msb := by
    have : holds F1 8 = (x &&& x).msb := rfl
    rw [this, BitVec.and_self]
  cases hx : (R 7).msb with
  | false =>
    rw [if_neg (by decide)]
    have hj : holds F1 8 = false := sign.trans hx
    have hu : utod x = Float.of_long x := if_neg (by rw [highBit, hx]; decide)
    have hf : utof x = Float32'.of_long x := if_neg (by rw [highBit, hx]; decide)
    let X1 := set X 0 (X 0 ^^^ X 0)
    let X2 := set X1 0 (if double then Float.to_bits (Float.of_long x) else single (X1 0) (Float32'.to_bits (Float32'.of_long x)))
    refine ⟨_,leaf hold range (F' := F1) c0 go rfl (leaf hold range (next := 5) (F' := F1) (R' := R) (X' := X) c3 go ?_
      (leaf hold range (F' := F1) (R' := R) (X' := X1) c5 go rfl
      (leaf hold range (F' := F1) (R' := R) (X' := X2) c9 go ?_ (leaf_ret hold range c14 go)))),
      left_ret (fun _ _ => rfl),?_⟩
    · simp only [Op.exec, Option.map_some, Option.getD_some, hj, Bool.false_eq_true, if_false]
      rfl
    · cases double <;> rfl
    · cases double
      · rw [if_neg (by decide)]
        exact (congrArg low (same _ _ _)).trans ((low_single _ _).trans (congrArg _ hf.symm))
      · rw [if_pos rfl]
        exact (same X1 0 (Float.to_bits (Float.of_long x))).trans (congrArg Float.to_bits hu.symm)
  | true =>
    rw [if_pos rfl]
    have hj : holds F1 8 = true := sign.trans hx
    let y := halfOdd x
    have hu : utod x = Float.add (Float.of_long y) (Float.of_long y) := if_pos hx
    have hf : utof x = Float32'.add (Float32'.of_long y) (Float32'.of_long y) := if_pos hx
    let R1 := set R 0 x
    let R2 := set R1 0 (x >>> 1)
    let R3 := set R2 7 (x &&& BitVec.ofInt 64 1)
    let R4 := set R3 0 y
    let X1 := set X 0 (X 0 ^^^ X 0)
    let X2 := set X1 0 (if double then Float.to_bits (Float.of_long y) else single (X1 0) (Float32'.to_bits (Float32'.of_long y)))
    let X3 := set X2 0 (if double then Float.to_bits (utod x) else single (X2 0) (Float32'.to_bits (utof x)))
    let F2 := (Shift.apply .shr x 1 F1 (choices 3)).2
    let F3 := settle (logicFlags (x &&& BitVec.ofInt 64 1)) (choices 4)
    let F4 := settle (logicFlags y) (choices 5)
    have g (r) (h0 : r ≠ 0) (h7 : r ≠ 7) : R4 r = R r :=
      (other _ h0).trans ((other _ h7).trans ((other _ h0).trans (other _ h0)))
    have go1 : R1 rsp ≠ BitVec.ofNat 64 (E.w.top + 8) := go
    have go2 : R2 rsp ≠ BitVec.ofNat 64 (E.w.top + 8) := go
    have go3 : R3 rsp ≠ BitVec.ofNat 64 (E.w.top + 8) := go
    have go4 : R4 rsp ≠ BitVec.ofNat 64 (E.w.top + 8) := go
    refine ⟨_,leaf hold range (F' := F1) c0 go rfl (leaf hold range (next := 15) (F' := F1) (R' := R) (X' := X) c3 go ?_
      (leaf hold range (F' := F1) (R' := R1) (X' := X) c15 go rfl
      (leaf hold range (R' := R2) (F' := F2) (X' := X) c18 go1 ?_
      (leaf hold range (R' := R3) (F' := F3) (X' := X) c21 go2 ?_
      (leaf hold range (R' := R4) (F' := F4) (X' := X) c25 go3 ?_
      (leaf hold range (R' := R4) (F' := F4) (X' := X1) c28 go4 rfl
      (leaf hold range (R' := R4) (F' := F4) (X' := X2) c32 go4 ?_
      (leaf hold range (R' := R4) (F' := F4) (X' := X3) c37 go4 ?_ (leaf_ret hold range c41 go4))))))))),
      left_ret (fun r hr => g r (by revert r; decide) (by revert r; decide)),?_⟩
    · simp only [Op.exec, Option.map_some, Option.getD_some, hj, if_true, E.at_disp]
      rfl
    · rfl
    · rfl
    · rfl
    · cases double <;> rfl
    · have d (v : Float) : Float.of_bits (set X1 0 (Float.to_bits v) 0) = v := by rw [same, Float.of_to_bits]
      have e (v : Float32') (z : Word) : Float32'.of_bits (low (set X1 0 (single z (Float32'.to_bits v)) 0)) = v := by
        rw [same, low_single, Float32'.of_to_bits]
      cases double
      · change some (State.mk _ R4 F4 mem (set X2 0 (single (X2 0) (Float32'.to_bits (Float32'.add
          (Float32'.of_bits (low (set X1 0 (single (X1 0) (Float32'.to_bits (Float32'.of_long y))) 0)))
          (Float32'.of_bits (low (set X1 0 (single (X1 0) (Float32'.to_bits (Float32'.of_long y))) 0)))))))) = _
        rw [e, ← hf]
        rfl
      · change some (State.mk _ R4 F4 mem (set X2 0 (Float.to_bits (Float.add
          (Float.of_bits (set X1 0 (Float.to_bits (Float.of_long y)) 0))
          (Float.of_bits (set X1 0 (Float.to_bits (Float.of_long y)) 0)))))) = _
        rw [d, ← hu]
        rfl
    · cases double
      · rw [if_neg (by decide)]
        exact (congrArg low (same _ _ _)).trans (low_single _ _)
      · rw [if_pos rfl]
        exact same X2 0 (Float.to_bits (utod x))
/-- The word at a distance from the end of an instruction. -/
private def wordAt (E : Env) (f : Fn) (mm : Machine.Mem) (next : Nat) (disp : Int) : Word :=
  BitVec.ofNat 64 (read mm (E.at f next + BitVec.ofInt 64 disp).toNat 8)

theorem truncation_run {a b c : Int} (code : ∀ l ∈ (Helper.dtou a b c).code, f.fetch l.1 = some l.2)
    (ha : wordAt E f mm 8 a = I64.repr 0x43e0000000000000) (hb : wordAt E f mm 24 b = I64.repr 0x43e0000000000000)
    (hc : wordAt E f mm 36 c = I64.repr 0x8000000000000000)
    {s : State} (hm : s.mem = mm) (hr : s.rip = E.at f (0 : Nat)) (go : ¬ E.Stop s) (choices : Nat → Flags)
    {v : Float} {n : Int64} (hv : s.xmm 0 = Float.to_bits v) (hn : dtou v = some n) :
    ∃ t, Steps E.Stop choices s ((if Float.cmp .Cge v (Float.of_bits (I64.repr 0x43e0000000000000)) then [0,8,16,24,29,36]
      else [0,8,10,15]).map fun p : Nat => E.at f p) t ∧ Left s t ∧ t.regs 0 = n := by
  obtain ⟨rip,R,F,mem,X⟩ := s
  dsimp only at hm hr hv
  subst hm hr
  have go : R rsp ≠ BitVec.ofNat 64 (E.w.top + 8) := go
  simp only [Helper.code, List.forall_mem_cons] at code
  obtain ⟨c0,c8,c10,c15,c16,c24,c29,c36,_⟩ := code
  have hv : Float.of_bits (X 0) = v := by rw [hv, Float.of_to_bits]
  let F1 := orderFlags (Float.cmp .Ceq v floatBias) (Float.cmp .Cge v floatBias) (Float.ordered v floatBias)
  have atLeast : holds F1 3 = Float.cmp .Cge v floatBias := by
    have : holds F1 3 = !!Float.cmp .Cge v floatBias := rfl
    rw [this, Bool.not_not]
  have first : (Op.constantV none 0 a).exec (E.at f (8 : Nat)) (choices 0) ⟨E.at f (0 : Nat),R,F,mem,X⟩ =
      some ⟨E.at f (8 : Nat),R,F1,mem,X⟩ := by
    change some (State.mk _ R (orderFlags (Float.cmp .Ceq (Float.of_bits (X 0)) (Float.of_bits (wordAt E f mem 8 a)))
      (Float.cmp .Cge (Float.of_bits (X 0)) (Float.of_bits (wordAt E f mem 8 a)))
      (Float.ordered (Float.of_bits (X 0)) (Float.of_bits (wordAt E f mem 8 a)))) mem X) = _
    rw [ha, hv]
    rfl
  rw [show Float.of_bits (I64.repr 0x43e0000000000000) = floatBias from rfl]
  unfold dtou at hn
  cases hx : Float.cmp .Cge v floatBias with
  | false =>
    rw [hx, if_neg (by decide)] at hn
    rw [if_neg (by decide)]
    have hj := atLeast.trans hx
    let R1 := set R 0 (fits (Float.to_long (Float.of_bits (X 0))))
    refine ⟨_,leaf hold range (F' := F1) c0 go first (leaf hold range (next := 10) (F' := F1) (R' := R) (X' := X) c8 go ?_
      (leaf hold range (F' := F1) (R' := R1) (X' := X) c10 go rfl (leaf_ret hold range c15 (R := R1) go))),
      left_ret (fun r hr => other _ (by revert r; decide)),?_⟩
    · simp only [Op.exec, Option.map_some, Option.getD_some, hj, Bool.false_eq_true, if_false]
      rfl
    · change fits (Float.to_long (Float.of_bits (X 0))) = n
      rw [hv, hn]
      rfl
  | true =>
    rw [hx, if_pos rfl] at hn
    rw [if_pos rfl]
    have hj := atLeast.trans hx
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hn
    let X1 := set X 0 (Float.to_bits (Float.sub v floatBias))
    let R1 := set R 0 z
    let R2 := set R1 0 (z + intBias)
    refine ⟨_,leaf hold range (F' := F1) c0 go first (leaf hold range (next := 16) (F' := F1) (R' := R) (X' := X) c8 go ?_
      (leaf hold range (F' := F1) (R' := R) (X' := X1) c16 go ?_ (leaf hold range (F' := F1) (R' := R1) (X' := X1) c24 go ?_
      (leaf hold range (F' := settle (addFlags z intBias) (choices 4)) (R' := R2) (X' := X1) c29 (R := R1) go ?_
        (leaf_ret hold range c36 (R := R2) go))))),
      left_ret (fun r hr => (other _ (by revert r; decide)).trans (other _ (by revert r; decide))),?_⟩
    · simp only [Op.exec, Option.map_some, Option.getD_some, hj, if_true, E.at_disp]
      rfl
    · change some (State.mk _ R F1 mem (set X 0 (Float.to_bits (Float.sub (Float.of_bits (X 0)) (Float.of_bits (wordAt E f mem 24 b)))))) = _
      rw [hb, hv]
      rfl
    · change some (State.mk _ (set R 0 (fits (Float.to_long (Float.of_bits (set X 0 (Float.to_bits (Float.sub v floatBias)) 0))))) F1 mem X1) = _
      rw [same, Float.of_to_bits, hz]
      rfl
    · change some (State.mk _ (set R1 0 (set R 0 z 0 + wordAt E f mem 36 c)) (settle (addFlags (set R 0 z 0) (wordAt E f mem 36 c)) (choices 4)) mem X1) = _
      rw [hc, same]
      rfl
    · have h0 : (0 : Reg) ≠ rsp := by decide
      have e : I64.add z intBias = z + intBias := by unfold I64.add; rfl
      have e' : R2 0 = z + intBias := by with_reducible exact same R1 0 (z + intBias)
      change set R2 rsp (R2 rsp + 8) 0 = I64.add z intBias
      rw [other (g := R2) (R2 rsp + 8) h0, e, e']

end Run

/-! ## In the simulation -/

/-- The builtin function whose meaning CompCert gives to the name. -/
def Helper.builtin : Helper → builtin_function
  | .utod => .BI_standard .BI_i64_utod
  | .utof => .BI_standard .BI_i64_utof
  | .dtou .. => .BI_standard .BI_i64_dtou

theorem Helper.lookup (k : Helper) : lookup_builtin_function k.name k.sig = some k.builtin := by
  cases k with
  | utod | utof => decide +kernel
  | dtou =>
    change lookup_builtin_function "__compcert_i64_dtou" ⟨[.Xfloat],.Xlong,cc_default⟩ = some (.BI_standard .BI_i64_dtou)
    decide +kernel

private theorem dtou_inv {x : Float} {v : Val} (h : builtin_function_sem (.BI_standard .BI_i64_dtou) [.Vfloat x] = some v) :
    ∃ n, v = .Vlong n ∧ dtou x = some n := by
  obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp (show (Float.to_longu x).map Val.Vlong = some v from h)
  exact ⟨n,rfl,LCC.Runtime.X86.dtou_correct x n hn⟩

/-- A constant of the pool is read. -/
private theorem pooled_word {E : Env} {ge : genv} (good : E.Good ge) {f : Fn} (hf : f ∈ E.table) {mm : Machine.Mem}
    (ho : E.Outside mm) {x : Import} {body : Bytes} {next : Nat} {disp : Int} {n : Nat} (hn : n < 2^64)
    (h : ∃ c ∈ f.pool, (c.1 : Int) = x.addr + next + disp ∧ c.2 = digits 8 n) :
    wordAt E (f.leaf x body) mm next disp = BitVec.ofNat 64 n := by
  obtain ⟨⟨a,xs⟩,hc,ha,rfl⟩ := h
  dsimp only at ha
  have hold := good.remains hf ho (.tail _ hc)
  have hr := good.range f hf _ (.tail _ hc)
  dsimp only at hold hr
  rw [digits_length] at hr
  have hp : (E.at (f.leaf x body) next + BitVec.ofInt 64 disp).toNat = E.bias + a := by
    rw [E.at_disp]
    unfold Env.at Fn.leaf
    dsimp only
    rw [show ((E.bias : Int) + x.addr + ((next : Int) + disp)) = ((E.bias + a : Nat) : Int) by omega,
      BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  unfold wordAt
  rw [hp, read_bytes (x := n) fun k hk => ?_, Nat.mod_eq_of_lt (by omega)]
  unfold Machine.Holds at hold
  rw [digits_length] at hold
  have h1 : (Machine.fetch mm (E.bias + a) 8)[k]? = some (mm (E.bias + a + k)) := by
    unfold Machine.fetch
    rw [List.getElem?_map, List.getElem?_range hk]
    rfl
  rw [hold, digits_get hk] at h1
  exact (Option.some.inj h1).symm

private theorem places_long {res : Xtype} : Open.places ⟨[.Xlong],res,cc_default⟩ = some [.int .RDI] := rfl

private theorem places_float {res : Xtype} : Open.places ⟨[.Xfloat],res,cc_default⟩ = some [.float .XMM0] := rfl

/-- From the entry of a function with code in the image to the return. -/
theorem Waits.assisted {E : Env} {ge : genv} (good : E.Good ge) {rs m s x k} (hw : Waits E rs m s x)
    (hk : x.helper = some k) (sound : ∀ f ∈ E.table, x ∈ f.imports → k.Sound f x) (ready : k.path rs ≠ [])
    {bf sg st tr} (hb : Open.helper x.ef = some (bf,sg)) (one : Open.assist bf sg rs m = some (st,tr))
    (choices : Nat → Flags) :
    ∃ t, tr = E0 ∧ Steps E.Stop choices s ((k.path rs).map fun n => BitVec.ofNat 64 (E.bias + (x.addr + n))) t ∧
      t.mem = s.mem ∧ (E.renew t.mem).Good ge ∧ Arrives (E.renew t.mem) st t := by
  obtain ⟨f,hf,hx⟩ := hw.member
  obtain ⟨e,cs,h⟩ := hw.entered
  obtain ⟨hname,hsig,⟨⟨_,body⟩,hc,rfl,code⟩,words⟩ := sound f hf hx
  dsimp only at code
  have hbf : bf = k.builtin ∧ sg = k.sig := by
    simp only [Import.ef, hk, Option.isSome_some, if_true, hname, hsig] at hb
    unfold Open.helper at hb
    dsimp only at hb
    rw [k.lookup] at hb
    cases hb
    exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := hbf
  obtain ⟨b,sp,ps,vs,v,ra,hs,hp,hvs,_,hn,_,hF,top,rfl⟩ := Open.respond_inv one
  rw [h.sp] at hs
  cases hs
  obtain ⟨v',hv,he⟩ := Option.map_eq_some_iff.mp (show (builtin_function_sem k.builtin vs).map (·,E0) = _ from hF)
  cases he
  obtain ⟨hreg,_⟩ := h.rsp_eq good
  have go : ¬ E.Stop s := not_stop good.fits (j := e) (by
    have := h.low
    have := good.fits.limit
    have := outer_eq
    omega) hreg
  have hold : Machine.Holds s.mem (E.bias + (f.leaf x body).addr) (f.leaf x body).body := good.remains hf h.outside (.tail _ hc)
  have range : E.bias + (f.leaf x body).addr + (f.leaf x body).body.length ≤ 2^64 := good.range f hf _ (.tail _ hc)
  have at_ (n : Nat) : E.at (f.leaf x body) n = BitVec.ofNat 64 (E.bias + (x.addr + n)) := by
    unfold Env.at Fn.leaf
    dsimp only
    rw [← BitVec.ofInt_natCast]
    exact congrArg (BitVec.ofInt 64) (by omega)
  have rip : s.rip = E.at (f.leaf x body) (0 : Nat) := by rw [at_, hw.rip, Nat.add_zero]
  -- The machine arrives with the value.
  suffices ∃ t, Steps E.Stop choices s ((k.path rs).map fun n : Nat => E.at (f.leaf x body) n) t ∧ Left s t ∧
      Shows v (result k.sig t) by
    obtain ⟨t,ht,hl,hr⟩ := this
    have hm (a) : t.mem a = s.mem a := congrFun hl.mem a
    have good' := h.renews good (mm := t.mem) fun a _ _ => hm a
    have ha := h.answered good x.result_short top (hr.clean hn).rel (fun _ => hr.clean hn) hl.rip hl.sp hl.kept
      (fun a _ _ => hm a) (fun _ _ _ i _ _ => hm _) good'
    simp only [at_] at ht
    exact ⟨t,rfl,ht,hl.mem,good',ha⟩
  have hdi := h.regs .RDI
  have hx0 := h.floats .XMM0
  have inXmm {sg : Signature} (h : Open.outcome sg = .FR .XMM0) (t : State) : result sg t = t.xmm 0 := if_pos h
  have inRax {sg : Signature} (h : Open.outcome sg = .IR .RAX) (t : State) : result sg t = t.regs 0 :=
    if_neg (by rw [h]; exact nofun)
  cases k with
  | utod =>
    rw [show Open.places Helper.utod.sig = _ from places_long] at hp
    cases hp
    obtain rfl : [rs (.IR .RDI)] = vs := Option.some.inj hvs
    unfold Helper.path at ready ⊢
    dsimp only at ready ⊢
    split at ready
    · next y hy =>
      rw [hy] at hdi hv
      cases hdi
      obtain ⟨t,ht,hl,hr⟩ := unsigned_run hold range (double := true) code rfl rip go choices
      refine ⟨t,ht,hl,?_⟩
      rw [show Helper.utod.builtin = .BI_standard .BI_i64_utod from rfl, LCC.Runtime.X86.utod_builtin] at hv
      cases hv
      rw [inXmm rfl]
      exact hr
    · exact absurd rfl ready
  | utof =>
    rw [show Open.places Helper.utof.sig = _ from places_long] at hp
    cases hp
    obtain rfl : [rs (.IR .RDI)] = vs := Option.some.inj hvs
    unfold Helper.path at ready ⊢
    dsimp only at ready ⊢
    split at ready
    · next y hy =>
      rw [hy] at hdi hv
      cases hdi
      obtain ⟨t,ht,hl,hr⟩ := unsigned_run hold range (double := false) code rfl rip go choices
      refine ⟨t,ht,hl,?_⟩
      rw [show Helper.utof.builtin = .BI_standard .BI_i64_utof from rfl, LCC.Runtime.X86.utof_builtin] at hv
      cases hv
      rw [inXmm rfl]
      exact hr
    · exact absurd rfl ready
  | dtou a b c =>
    rw [show Open.places (Helper.dtou a b c).sig = _ from places_float] at hp
    cases hp
    obtain rfl : [rs (.FR .XMM0)] = vs := Option.some.inj hvs
    unfold Helper.path at ready ⊢
    dsimp only at ready ⊢
    split at ready
    · next y hy =>
      rw [hy] at hx0 hv
      obtain ⟨n,rfl,hn'⟩ := dtou_inv hv
      simp only [Helper.words, List.forall_mem_cons] at words
      obtain ⟨w1,w2,w3,_⟩ := words
      obtain ⟨t,ht,hl,hr⟩ := truncation_run hold range code (pooled_word good hf h.outside (by decide) w1)
        (pooled_word good hf h.outside (by decide) w2) (pooled_word good hf h.outside (by decide) w3) rfl rip go choices hx0 hn'
      refine ⟨t,ht,hl,?_⟩
      rw [inRax rfl]
      exact hr
    · exact absurd rfl ready

end LCC.Binary.Calls
