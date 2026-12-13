/- Remaining arithmetic instruction sequences, conversions and software
   division clobbers. -/
import LCC.ARM.OperationProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Freg Asm.ShiftOp Asm.Instruction

variable {cfg : Config} {syms : Symbols} {vp : ValidPtr} {ms : Mach.regset} {sp : Val}
  {rs : Regset} {k tc : Code} {dst a z : Mreg} {v : Val} {d x : Ireg}

/-- Clobbers that affect Mach registers are explicitly accounted for. -/
def Results (cfg : Config) (syms : Symbols) (vp : ValidPtr) (rs : Regset)
    (k : Code) (dst : Mreg) (v : Val) (clobbers : List Mreg) (c : Code) : Prop :=
  ∃ out, Straight cfg syms vp c rs k out ∧ Lessdef v (out (preg_of dst)) ∧
    out (IR SP) = rs (IR SP) ∧
    ∀ r, r ≠ dst → r ∉ clobbers → out (preg_of r) = rs (preg_of r)

theorem RegWrites.results {clobbers : List Mreg}
    (h : RegWrites cfg syms vp rs k dst v tc) :
    Results cfg syms vp rs k dst v clobbers tc := by
  obtain ⟨out, run, res, keep⟩ := h
  refine ⟨out,run,res,keep _ (Ne.symm (preg_of_data dst).2.1) (by decide) rfl,?_⟩
  intro r ne _
  exact keep _ (fun e => ne (preg_of_injective e)) (preg_of_data r).2.2.1 (by cases r <;> rfl)

private theorem cast_equation (val : Val) (w : Int32) (h : w = 8 ∨ w = 16) :
    Val.shr (Val.shl val (Vint (I32.sub 32 w))) (Vint (I32.sub 32 w)) =
      Val.sign_ext w.toNat val := by
  cases val <;> try rfl
  next n =>
    rcases h with rfl|rfl
    · exact congrArg Vint (I32.sign_ext_shr_shl 8 n (by decide) (by decide)).symm
    · exact congrArg Vint (I32.sign_ext_shr_shl 16 n (by decide) (by decide)).symm

private theorem sign_ext_zero (val : Val) (w : Nat) :
    Val.sign_ext w (Val.shru val (Vint 0)) = Val.sign_ext w val := by
  cases val <;> rfl

theorem cast_writes (w : Int32) (h : w = 8 ∨ w = 16) :
    Writes cfg syms vp rs k d (Val.sign_ext w.toNat (rs (IR x)))
      (if cfg.thumb2_support then Psbfx d x 0 w :: k
       else Pmov d (SOlsl x (I32.sub 32 w)) :: Pmov d (SOasr d (I32.sub 32 w)) :: k) := by
  split
  · apply writes_plain
    change some (nextinstr (set rs (IR d) (Val.sign_ext w.toNat (Val.shru (rs (IR x)) (Vint 0))))) = _
    rw [sign_ext_zero]
  let n := I32.sub 32 w
  let mid := nextinstr_nf (set rs (IR d) (Val.shl (rs (IR x)) (Vint n)))
  let out := nextinstr_nf (set mid (IR d) (Val.sign_ext w.toNat (rs (IR x))))
  have e : exec_data cfg syms vp (Pmov d (SOasr d n)) mid = some out := by
    change some (nextinstr_nf (set mid (IR d) (Val.shr (mid (IR d)) (Vint n)))) = _
    have write : mid (IR d) = Val.shl (rs (IR x)) (Vint n) := set_same ..
    rw [write,cast_equation _ w h]
  refine ⟨out, .cons (mid := mid) rfl rfl (.one e rfl), set_same .., ?_⟩
  intro t ne ok
  have first : mid t = rs t := by
    cases t <;> first | contradiction | exact set_other rs (IR d) (Val.shl (rs (IR x)) (Vint n)) _ ne
  have second : out t = mid t := by
    cases t <;> first | contradiction | exact set_other mid (IR d) (Val.sign_ext w.toNat (rs (IR x))) _ ne
  exact second.trans first

theorem cast_register (w : Int32) (h : w = 8 ∨ w = 16) (ag : Agree ms sp rs)
    (hd : ireg_of dst = .ok d) (hx : ireg_of a = .ok x) :
    RegWrites cfg syms vp rs k dst (Val.sign_ext w.toNat (ms a))
      (if cfg.thumb2_support then Psbfx d x 0 w :: k
       else Pmov d (SOlsl x (I32.sub 32 w)) :: Pmov d (SOasr d (I32.sub 32 w)) :: k) := by
  refine .integer (ireg_of_ok hd) (cast_writes w h) ?_
  obtain he|he := ag.integer hx
  · rw [he]; exact .inl rfl
  · rw [he]; exact .inr rfl

theorem shrx_register {n : Int32} (ag : Agree ms sp rs)
    (hd : ireg_of dst = .ok d) (hx : ireg_of a = .ok x)
    (ev : Val.shrx (ms a) (Vint n) = some v) :
    RegWrites cfg syms vp rs k dst v
      (if n = 0 then Pmov d (SOreg x) :: k
       else Pmov IR14 (SOasr x 31) :: Padd IR14 x (SOlsr IR14 (I32.sub 32 n)) ::
         Pmov d (SOasr IR14 n) :: k) := by
  have input := ag.integer hx
  cases he : ms a <;> rw [he] at ev input <;> try contradiction
  next val =>
    have eq : rs (IR x) = Vint val := (input.resolve_left (by simp)).symm
    simp only [Val.shrx] at ev
    split at ev <;> try contradiction
    next small =>
      cases ev
      split
      next hz =>
        subst n
        rw [show I32.shrx val 0 = val from I32.shrx_zero _]
        apply RegWrites.integer (ireg_of_ok hd)
        · apply writes_nf; rfl
        · exact .inr eq.symm
      next hn =>
        have low : I32.ltu n I32.iwordsize := by
          simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at *
          change n.toNat < 31 at small
          change n.toNat < 32
          omega
        have high : I32.ltu (I32.sub 32 n) I32.iwordsize := by
          have nz : n.toNat ≠ 0 := fun h => hn (BitVec.eq_of_toNat_eq h)
          simp only [I32.ltu, BitVec.ult_eq_decide, decide_eq_true_eq] at small ⊢
          change n.toNat < 31 at small
          rw [I32.sub, BitVec.toNat_sub]
          change (2^32 - n.toNat + 32) % 2^32 < 32
          omega
        let sign := I32.shr val 31
        let biased := I32.add val (I32.shru sign (I32.sub 32 n))
        let r1 := nextinstr_nf (set rs (IR IR14) (Vint sign))
        let r2 := nextinstr_nf (set r1 (IR IR14) (Vint biased))
        let out := nextinstr_nf (set r2 (IR d) (Vint (I32.shr biased n)))
        have e1 : exec_data cfg syms vp (Pmov IR14 (SOasr x 31)) rs = some r1 := by
          simp only [exec_data,eval_shift_op,eq]
          rfl
        have e2 : exec_data cfg syms vp (Padd IR14 x (SOlsr IR14 (I32.sub 32 n))) r1 = some r2 := by
          have rx : r1 (IR x) = Vint val :=
            (set_other rs (IR IR14) (Vint sign) (IR x)
              (by rw [← ireg_of_ok hx]; exact (preg_of_data a).2.2.1)).trans eq
          have ra : r1 (IR IR14) = Vint sign := rfl
          simp only [exec_data,eval_shift_op,rx,ra,Val.shru,if_pos high]
          rfl
        have e3 : exec_data cfg syms vp (Pmov d (SOasr IR14 n)) r2 = some out := by
          have ra : r2 (IR IR14) = Vint biased := rfl
          simp only [exec_data,eval_shift_op,ra,Val.shr,if_pos low]
          rfl
        refine ⟨out,.cons e1 rfl (.cons e2 rfl (.one e3 rfl)), ?_, ?_⟩
        · rw [ireg_of_ok hd,I32.shrx_shr_2 _ _ small]
          exact .inr (set_same r2 (IR d) (Vint (I32.shr biased n))).symm
        · rw [ireg_of_ok hd]
          intro t ne nr ok
          have k1 : r1 t = rs t := by
            cases t <;> first | contradiction | exact set_other rs (IR IR14) (Vint sign) _ nr
          have k2 : r2 t = r1 t := by
            cases t <;> first | contradiction | exact set_other r1 (IR IR14) (Vint biased) _ nr
          have k3 : out t = r2 t := by
            cases t <;> first | contradiction | exact set_other r2 (IR d) (Vint (I32.shr biased n)) _ ne
          exact k3.trans (k2.trans k1)

end LCC.ARM.Asmgen
