/- Truncating division by powers of two: add a sign-dependent bias
   before the final arithmetic shift. -/
import LCC.AArch64.AsmRegister

namespace LCC.AArch64.Asmgen
open Asm

def rounded_op (sz : Isize) (n : Int32) : Operation :=
  match sz with
  | .W => .Oshrximm n
  | .X => .Oshrlximm n

def rounded_value (sz : Isize) (n : Int32) (x : Val) :=
  if n = I32.zero then x else
  match sz with
  | .W => Val.shr (Val.add x (Val.shru (Val.shr x (.Vint (I32.repr 31)))
      (.Vint (I32.sub I32.iwordsize n)))) (.Vint n)
  | .X => Val.shrl (Val.addl x (Val.shrlu (Val.shrl x (.Vint (I32.repr 63)))
      (.Vint (I32.sub I64.iwordsize' n)))) (.Vint n)

theorem rounded_eval (sz : Isize) (n : Int32) {sg : Mach.genv} {ms : Mach.regset}
    {rs : Regset} {sp x : Val} {a : Mreg} {m : Mem} (agree : Agree ms rs)
    (ev : eval_operation sg sp (rounded_op sz n) (Mach.reglist ms [a]) m = some x) :
    x = rounded_value sz n (rs (preg_of a)) := by
  have eq : ms a = rs (preg_of a) := by
    have ld := agree a
    simp only [Mach.reglist, List.map_cons, List.map_nil] at ev
    generalize ms a = y at ev ld ⊢
    cases ld
    · rfl
    · cases sz <;> change (none : Option Val) = some x at ev <;> cases ev
  unfold rounded_value
  have test : (I32.eq n I32.zero = true) = (n = I32.zero) := by simp [I32.eq]
  rw [← eq]
  cases sz
  · have h := Val.shrx_shr_2 n (ms a) x ev
    simp only [test] at h
    exact h
  · have h := Val.shrxl_shrl_2 n (ms a) x ev
    simp only [test] at h
    exact h

private theorem or_shr (v : Val) (n : Int32) :
    Val.or (.Vint I32.zero) (Val.shr v (.Vint n)) = Val.shr v (.Vint n) := by
  cases v <;> try rfl
  simp only [Val.shr]
  split
  · simp [Val.or, I32.or, show I32.zero = 0 from rfl]
  · rfl

private theorem or_shrl (v : Val) (n : Int32) :
    Val.orl (.Vlong I64.zero) (Val.shrl v (.Vint n)) = Val.shrl v (.Vint n) := by
  cases v <;> try rfl
  simp only [Val.shrl]
  split
  · simp [Val.orl, I64.or, show I64.zero = 0 from rfl]
  · rfl

theorem shrx32_plan (rel : Relocation) (ge : Asm.Genv) (rs : Regset)
    (rd ra : Ireg) (n : Int32) (k : Code) (safe : ra ≠ .X16) :
    Writes rel ge (.IR rd) (rounded_value .W n (rs (.IR ra))) k (shrx32 rd ra n k) rs := by
  unfold shrx32 rounded_value
  split
  · exact .last (by simp) (fun _ _ => rfl)
  · let x := rs (.IR ra)
    let y := Val.shr x (.Vint (I32.repr 31))
    let z := Val.add x (Val.shru y (.Vint (I32.sub I32.iwordsize n)))
    let t := write rs (.IR .X16) y
    let u := write t (.IR .X16) z
    refine .first (p := .IR .X16) (x := y) (.inr rfl) (by simp) ?_
      (.first (p := .IR .X16) (x := z) (.inr rfl) (by simp) ?_ (.last (by simp) ?_))
    · intro tf m
      change Outcome.Next (write rs (.IR .X16) (Val.or (.Vint I32.zero)
        (Val.shr x (.Vint (I32.repr 31))))) m = _
      rw [or_shr]
    · intro tf m
      change Outcome.Next (write t (.IR .X16) (Val.add (t (.IR ra))
        (Val.shru (t (.IR .X16)) (.Vint (I32.sub I32.iwordsize n))))) m = _
      have read : t (.IR ra) = x := (write_effect rs .X16 y).preserved _ (by simp) (by simp [safe])
      rw [read, show t (.IR .X16) = y from (write_effect rs .X16 y).result]
    · intro tf m
      change Outcome.Next (write u (.IR rd) (Val.or (.Vint I32.zero)
        (Val.shr (u (.IR .X16)) (.Vint n)))) m = _
      rw [or_shr, show u (.IR .X16) = z from (write_effect t .X16 z).result]

theorem shrx64_plan (rel : Relocation) (ge : Asm.Genv) (rs : Regset)
    (rd ra : Ireg) (n : Int32) (k : Code) (safe : ra ≠ .X16) :
    Writes rel ge (.IR rd) (rounded_value .X n (rs (.IR ra))) k (shrx64 rd ra n k) rs := by
  unfold shrx64 rounded_value
  split
  · exact .last (by simp) (fun _ _ => rfl)
  · let x := rs (.IR ra)
    let y := Val.shrl x (.Vint (I32.repr 63))
    let z := Val.addl x (Val.shrlu y (.Vint (I32.sub I64.iwordsize' n)))
    let t := write rs (.IR .X16) y
    let u := write t (.IR .X16) z
    refine .first (p := .IR .X16) (x := y) (.inr rfl) (by simp) ?_
      (.first (p := .IR .X16) (x := z) (.inr rfl) (by simp) ?_ (.last (by simp) ?_))
    · intro tf m
      change Outcome.Next (write rs (.IR .X16) (Val.orl (.Vlong I64.zero)
        (Val.shrl x (.Vint (I32.repr 63))))) m = _
      rw [or_shrl]
    · intro tf m
      change Outcome.Next (write t (.IR .X16) (Val.addl (t (.IR ra))
        (Val.shrlu (t (.IR .X16)) (.Vint (I32.sub I64.iwordsize' n))))) m = _
      have read : t (.IR ra) = x := (write_effect rs .X16 y).preserved _ (by simp) (by simp [safe])
      rw [read, show t (.IR .X16) = y from (write_effect rs .X16 y).result]
    · intro tf m
      change Outcome.Next (write u (.IR rd) (Val.orl (.Vlong I64.zero)
        (Val.shrl (u (.IR .X16)) (.Vint n)))) m = _
      rw [or_shrl, show u (.IR .X16) = z from (write_effect t .X16 z).result]


private def rounded_code (sz : Isize) (rd ra : Ireg) (n : Int32) (k : Code) :=
  match sz with
  | .W => shrx32 rd ra n k
  | .X => shrx64 rd ra n k

theorem rounded_plan (sz : Isize) (n : Int32) (rel : Relocation) (ge : Asm.Genv) (rs : Regset)
    {reloc : Ident → Bool} {a dst : Mreg} {k ac : Code}
    (tr : transl_op reloc (rounded_op sz n) [a] dst k = .ok ac) :
    Writes rel ge (preg_of dst) (rounded_value sz n (rs (preg_of a))) k ac rs := by
  have shape : transl_op reloc (rounded_op sz n) [a] dst k =
      Res.bind (ireg_of dst) (fun rd => Res.bind (ireg_of a) (fun ra =>
        .ok (rounded_code sz rd ra n k))) := by
    cases sz <;> rfl
  rw [shape] at tr
  obtain ⟨rd, hd, h⟩ := Res.bind_inversion tr
  obtain ⟨ra, ha, h⟩ := Res.bind_inversion h
  rw [ireg_of_eq hd, ireg_of_eq ha]
  have safe : ra ≠ .X16 := fun e => (preg_not_reserved a).1 ((ireg_of_eq ha).trans (congrArg Preg.IR e))
  cases sz <;> cases h
  · exact shrx32_plan rel ge rs rd ra n k safe
  · exact shrx64_plan rel ge rs rd ra n k safe

end LCC.AArch64.Asmgen
