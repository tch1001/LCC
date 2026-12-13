/- Integer/floating-point conversions and division, including all clobbers. -/
import LCC.ARM.ArithmeticProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Freg Asm.ShiftOp Asm.Instruction

variable {cfg : Config} {syms : Symbols} {vp : ValidPtr} {ms : Mach.regset} {sp : Val}
  {rs : Regset} {k tc : Code} {dst : Mreg} {v : Val} {d x y : Ireg}
  {op : Operation} {args : List Mreg}

theorem Results.of_integer {i : Asm.Instruction} {tmp : Regset} {clobbers : List Mreg}
    (hd : ireg_of dst = .ok d)
    (e : exec_data cfg syms vp i rs = some (nextinstr (set tmp (IR d) v)))
    (keepPC : tmp PC = rs PC) (keepSP : tmp (IR SP) = rs (IR SP))
    (keep : ∀ r, r ∉ clobbers → tmp (preg_of r) = rs (preg_of r)) :
    Results cfg syms vp rs k dst v clobbers (i :: k) := by
  have eq := ireg_of_ok hd
  refine ⟨_, .one e ?_, ?_, ?_, ?_⟩
  · rw [nextinstr,set_same,set_other _ _ _ _ (by simp),keepPC]
  · rw [eq]; exact .inr (set_same tmp (IR d) v).symm
  · have ne : IR SP ≠ IR d := eq ▸ Ne.symm (preg_of_data dst).2.1
    exact (set_other tmp (IR d) v _ ne).trans keepSP
  · intro r ne ok
    rw [nextinstr,set_other _ _ _ _ (preg_of_data r).1,
      set_other _ _ _ _ (fun h => ne (preg_of_injective (h.trans eq.symm))), keep _ ok]

theorem Results.of_conversion {i : Asm.Instruction}
    (hd : ireg_of dst = .ok d)
    (e : exec_data cfg syms vp i rs =
      some (nextinstr (set (set rs (FR FR6) Vundef) (IR d) v))) :
    Results cfg syms vp rs k dst v [.F6] (i :: k) := by
  apply Results.of_integer hd e rfl rfl
  intro r h
  apply set_other
  intro eq
  exact h (List.mem_singleton.mpr (preg_of_injective (a₂ := .F6) eq))

private def divTemps (cfg : Config) (rs : Regset) : Regset :=
  if cfg.hardware_idiv then rs else undef_regs
    [IR IR0, IR IR1, IR IR2, IR IR3, IR IR12, FR FR0, FR FR1, FR FR2, FR FR3,
      FR FR4, FR FR5, FR FR6, FR FR7] rs

private theorem division_result {i : Asm.Instruction}
    (hd : ireg_of dst = .ok d)
    (e : exec_data cfg syms vp i rs = some (nextinstr (set (divTemps cfg rs) (IR d) v))) :
    Results cfg syms vp rs k dst v (destroyed_by_op cfg .Odiv) (i :: k) := by
  apply Results.of_integer hd e
  · unfold divTemps; split <;> rfl
  · unfold divTemps; split <;> rfl
  · intro r h
    unfold divTemps
    split
    · rfl
    next hw =>
      simp only [destroyed_by_op, hw] at h
      cases r <;> first | rfl | simp at h

private theorem exec_division {i : Asm.Instruction} {fn : Val → Val → Option Val}
    (hd : ireg_of dst = .ok d)
    (div : fn (rs (IR x)) (rs (IR y)) = some v)
    (e : exec_data cfg syms vp i rs =
      (do let value ← fn (rs (IR x)) (rs (IR y))
          return nextinstr (set (divTemps cfg rs) (IR d) value))) :
    Results cfg syms vp rs k dst v (destroyed_by_op cfg .Odiv) (i :: k) := by
  rw [div] at e
  exact division_result hd e

inductive ExtraOp : Operation → List Mreg → Prop where
  | cast8 (a) : ExtraOp .Ocast8signed [a]
  | cast16 (a) : ExtraOp .Ocast16signed [a]
  | shrx (a n) : ExtraOp (.Oshrximm n) [a]
  | div (a b) : ExtraOp .Odiv [a,b]
  | divu (a b) : ExtraOp .Odivu [a,b]
  | intoffloat (a) : ExtraOp .Ointoffloat [a]
  | intuoffloat (a) : ExtraOp .Ointuoffloat [a]
  | floatofint (a) : ExtraOp .Ofloatofint [a]
  | floatofintu (a) : ExtraOp .Ofloatofintu [a]
  | intofsingle (a) : ExtraOp .Ointofsingle [a]
  | intuofsingle (a) : ExtraOp .Ointuofsingle [a]
  | singleofint (a) : ExtraOp .Osingleofint [a]
  | singleofintu (a) : ExtraOp .Osingleofintu [a]

set_option maxHeartbeats 1000000 in
theorem ExtraOp.correct (ok : ExtraOp op args) (ag : Agree ms sp rs)
    (tr : transl_op cfg op args dst k = .ok tc)
    (ev : eval_operation cfg syms sp op (Mach.reglist ms args) vp = some v) :
    Results cfg syms vp rs k dst v (destroyed_by_op cfg op) tc := by
  cases ok <;> simp only [Mach.reglist, List.map_cons, List.map_nil, eval_operation,
    Option.some.injEq] at ev <;> simp only [transl_op] at tr
  case div a b | divu a b =>
    obtain ⟨d,hd,h1⟩ := Res.bind_inversion tr
    obtain ⟨x,hx,h2⟩ := Res.bind_inversion h1
    obtain ⟨y,hy,h3⟩ := Res.bind_inversion h2
    split at h3 <;> try contradiction
    cases h3
    obtain ex|ex := ag.integer hx
    · rw [ex] at ev; contradiction
    obtain ey|ey := ag.integer hy
    · rw [ey] at ev; cases he : ms a <;> rw [he] at ev <;> contradiction
    rw [ex,ey] at ev
    exact exec_division hd ev rfl
  all_goals
    obtain ⟨d,hd,h1⟩ := Res.bind_inversion tr
    obtain ⟨x,hx,h2⟩ := Res.bind_inversion h1
    cases h2
  case cast8 a =>
    subst v
    exact (cast_register 8 (.inl rfl) ag hd hx).results
  case cast16 a =>
    subst v
    exact (cast_register 16 (.inr rfl) ag hd hx).results
  case shrx a n => exact (shrx_register ag hd hx ev).results
  case intoffloat a | intuoffloat a | intofsingle a | intuofsingle a =>
    obtain he|he := ag.floating hx
    · rw [he] at ev; contradiction
    rw [he] at ev
    apply Results.of_conversion hd
    simp only [exec_data,ev,Val.maketotal]
  all_goals
    obtain he|he := ag.integer hx
    · rw [he] at ev; contradiction
    rw [he] at ev
    apply RegWrites.results
    apply RegWrites.floating (freg_of_ok hd)
    · rfl
    · simp only [ev,Val.maketotal]
      exact .inr rfl

end LCC.ARM.Asmgen
