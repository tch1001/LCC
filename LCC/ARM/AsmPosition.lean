/- Plain ARM instructions do not depend on where they are in the code:
   moving the PC moves the PC of the result, and nothing else changes. -/
import LCC.ARM.Expanded
import LCC.ARM.Asmgenproof
import LCC.ARM.LabelProof

namespace LCC.ARM.Asm
open Preg

/-- The same registers at another address. -/
def at_ (rs : Regset) (v : Val) : Regset := set rs PC v

variable {rs : Regset} {v : Val}

@[simp] theorem at_pc : at_ rs v PC = v := set_same ..
@[simp] theorem at_ir {r : Ireg} : at_ rs v (IR r) = rs (IR r) := rfl
@[simp] theorem at_fr {r : Freg} : at_ rs v (FR r) = rs (FR r) := rfl
@[simp] theorem at_cr {b : Crbit} : at_ rs v (CR b) = rs (CR b) := rfl

theorem at_other {r : Preg} (h : r ≠ PC) : at_ rs v r = rs r := set_other _ _ _ _ h

theorem at_self : at_ rs (rs PC) = rs := by
  funext r; by_cases h : r = PC <;> simp [at_,set,h]

@[simp] theorem at_at {w : Val} : at_ (at_ rs v) w = at_ rs w := by
  funext r; by_cases h : r = PC <;> simp [at_,set,h]

@[simp] theorem set_at_ir {r : Ireg} {x : Val} : set (at_ rs v) (IR r) x = at_ (set rs (IR r) x) v := by
  funext p; cases p <;> simp [at_,set]

@[simp] theorem set_at_fr {r : Freg} {x : Val} : set (at_ rs v) (FR r) x = at_ (set rs (FR r) x) v := by
  funext p; cases p <;> simp [at_,set]

@[simp] theorem set_at_pc {x : Val} : set (at_ rs v) PC x = at_ rs x := at_at

@[simp] theorem nextinstr_at : nextinstr (at_ rs v) = at_ (nextinstr rs) (Val.offset_ptr v 1) := by
  funext p; cases p <;> simp [nextinstr,at_,set]

@[simp] theorem undef_flags_at : undef_flags (at_ rs v) = at_ (undef_flags rs) v := by
  funext p; cases p <;> rfl

@[simp] theorem set_flags_at {a b c d : Val} : set_flags (at_ rs v) a b c d = at_ (set_flags rs a b c d) v := by
  funext p; cases p with
  | CR b => cases b <;> rfl
  | _ => rfl

@[simp] theorem nextinstr_nf_at : nextinstr_nf (at_ rs v) = at_ (nextinstr_nf rs) (Val.offset_ptr v 1) := by
  simp [nextinstr_nf]

@[simp] theorem eval_shift_op_at {so : ShiftOp} : eval_shift_op so (at_ rs v) = eval_shift_op so rs := by
  cases so <;> rfl

@[simp] theorem eval_testcond_at {c : Testcond} : eval_testcond c (at_ rs v) = eval_testcond c rs := by
  cases c <;> rfl

@[simp] theorem compare_int_at {x y : Val} {vp : ValidPtr} :
    compare_int (at_ rs v) x y vp = at_ (compare_int rs x y vp) v := set_flags_at

@[simp] theorem compare_float_at {x y : Val} : compare_float (at_ rs v) x y = at_ (compare_float rs x y) v := by
  unfold compare_float; split <;> simp [compare_order]

@[simp] theorem compare_float32_at {x y : Val} :
    compare_float32 (at_ rs v) x y = at_ (compare_float32 rs x y) v := by
  unfold compare_float32; split <;> simp [compare_order]

@[simp] theorem addFlags_at {x y : Val} : addFlags (at_ rs v) x y = at_ (addFlags rs x y) v := by
  unfold addFlags; split <;> simp

theorem undef_regs_at {l : List Preg} (h : PC ∉ l) : undef_regs l (at_ rs v) = at_ (undef_regs l rs) v := by
  induction l generalizing rs with
  | nil => rfl
  | cons r l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [undef_regs,undef_regs,← ih h.2]
    congr 1
    funext p
    by_cases a : p = PC
    · subst a; simp [set,h.1]
    · simp [at_,set,a]

variable {cfg : Config} {ge : Symbols} {vp : ValidPtr} {f : Function} {i : Instruction} {m : Mem}

private def divide (cfg : Config) (op : Val → Val → Option Val) (d a b : Ireg) (rs : Regset) :
    Option Regset := do
  let v ← op (rs (IR a)) (rs (IR b))
  let rs' := if cfg.hardware_idiv then rs else undef_regs
    [IR .IR0, IR .IR1, IR .IR2, IR .IR3, IR .IR12, FR .FR0, FR .FR1, FR .FR2, FR .FR3,
      FR .FR4, FR .FR5, FR .FR6, FR .FR7] rs
  return nextinstr (set rs' (IR d) v)

private theorem divide_at {op : Val → Val → Option Val} {d a b : Ireg} :
    divide cfg op d a b (at_ rs v) = (divide cfg op d a b rs).map (at_ · (Val.offset_ptr v 1)) := by
  unfold divide
  simp only [at_ir]
  cases op (rs (IR a)) (rs (IR b)) with
  | none => rfl
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some]
    split
    · simp
    · rw [undef_regs_at (by decide)]; simp

theorem exec_data_at : exec_data cfg ge vp i (at_ rs v) =
    (exec_data cfg ge vp i rs).map (at_ · (Val.offset_ptr v 1)) := by
  cases i with
  | Psdiv d a b => exact divide_at (op := Val.divs)
  | Pudiv d a b => exact divide_at (op := Val.divu)
  | _ => first | rfl | simp [exec_data]

/-- An instruction that continues with the next one, wherever it is. -/
def Falls (cfg : Config) (ge : Symbols) (i : Instruction) (rs : Regset) (m : Mem) (rs' : Regset)
    (m' : Mem) : Prop :=
  rs' PC = Val.offset_ptr (rs PC) 1 ∧
  ∀ f v, exec_instr cfg ge f i (at_ rs v) m = some ⟨at_ rs' (Val.offset_ptr v 1), m'⟩

/-- An instruction that continues at a label. -/
def Jumps (cfg : Config) (ge : Symbols) (f : Function) (i : Instruction) (rs : Regset) (m : Mem)
    (rs' : Regset) (m' : Mem) : Prop :=
  ∃ l b pos, label_pos l 0 f.fn_code = some pos ∧ rs' PC = Vptr b (I32.repr pos) ∧
    (∃ o, rs PC = Vptr b o) ∧
    ∀ f' b' o pos', label_pos l 0 f'.fn_code = some pos' →
      exec_instr cfg ge f' i (at_ rs (Vptr b' o)) m = some ⟨at_ rs' (Vptr b' (I32.repr pos')), m'⟩

private theorem data_pc {rs' : Regset} (h : exec_data cfg ge vp i rs = some rs') :
    rs' PC = Val.offset_ptr (rs PC) 1 := by
  have e := exec_data_at (cfg := cfg) (ge := ge) (vp := vp) (i := i) (rs := rs) (v := rs PC)
  rw [at_self,h] at e
  simp only [Option.map_some,Option.some.injEq] at e
  rw [e]; exact at_pc

private theorem jump {l : Pos} {r : Regset} {s : State} (h : goto_label f l r m = some s) :
    ∃ b o pos, label_pos l 0 f.fn_code = some pos ∧ r PC = Vptr b o ∧
      s = ⟨at_ r (Vptr b (I32.repr pos)), m⟩ := by
  unfold goto_label at h
  obtain ⟨pos,hp,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  next b o e =>
  cases h
  exact ⟨b,o,pos,hp,e,rfl⟩

private theorem jumps_at {l : Pos} {r : Regset} {s : State} (h : goto_label f l r m = some s) :
    ∃ b pos, label_pos l 0 f.fn_code = some pos ∧ s.rs PC = Vptr b (I32.repr pos) ∧
      (∃ o, r PC = Vptr b o) ∧ s.m = m ∧
      ∀ (f' : Function) b' o pos', label_pos l 0 f'.fn_code = some pos' →
        goto_label f' l (at_ r (Vptr b' o)) m = some ⟨at_ s.rs (Vptr b' (I32.repr pos')), m⟩ := by
  obtain ⟨b,o,pos,hp,e,rfl⟩ := jump h
  refine ⟨b,pos,hp,by simp,⟨o,e⟩,rfl,?_⟩
  intro f' b' o pos' h
  simp [goto_label,h]

theorem plain_moves {rs' : Regset} {m' : Mem} (hp : plain i = true)
    (h : exec_instr cfg ge f i rs m = some ⟨rs',m'⟩) :
    Falls cfg ge i rs m rs' m' ∨ Jumps cfg ge f i rs m rs' m' := by
  unfold exec_instr at h
  split at h
  next r e =>
    cases h
    refine .inl ⟨data_pc e, fun f v => ?_⟩
    simp only [exec_instr,exec_data_at,e,Option.map_some]
  next e =>
    have none : ∀ v, exec_data cfg ge (Mem.valid_pointer m) i (at_ rs v) = none := by
      intro v; rw [exec_data_at,e]; rfl
    have load : ∀ {c a r}, (∀ f v, exec_misc cfg ge f i (at_ rs v) m = exec_load cfg c a r (at_ rs v) m) →
        exec_load cfg c a r rs m = some ⟨rs',m'⟩ → (r ≠ PC) → Falls cfg ge i rs m rs' m' := by
      intro c a r shape h ne
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine ⟨by simp [nextinstr,set_other _ _ _ _ (Ne.symm ne)], fun f v => ?_⟩
      simp only [exec_instr,none,shape,exec_load,hx,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      congr 2
      funext p
      by_cases h : p = PC
      · subst h; simp [nextinstr,set_other _ _ _ _ (Ne.symm ne)]
      · simp [nextinstr,at_,set,h]
    have store : ∀ {c a r}, (∀ f v, exec_misc cfg ge f i (at_ rs v) m = exec_store cfg c a r (at_ rs v) m) →
        exec_store cfg c a r rs m = some ⟨rs',m'⟩ → (r ≠ PC) → Falls cfg ge i rs m rs' m' := by
      intro c a r shape h ne
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      refine ⟨by simp [nextinstr], fun f v => ?_⟩
      simp [exec_instr,none,shape,exec_store,at_other ne,hx]
    cases i <;> first
      | (cases hp; done)
      | (cases h; done)
      | exact .inl (load (fun _ _ => by simp [exec_misc]) h (by simp))
      | exact .inl (store (fun _ _ => by simp [exec_misc]) h (by simp))
      | skip
    case Pb l =>
      obtain ⟨b,pos,hl,pc,o,rfl,all⟩ := jumps_at h
      exact .inr ⟨l,b,pos,hl,pc,o,fun f' b' o pos' hl' => by
        simp only [exec_instr,none]; exact all f' b' o pos' hl'⟩
    case Pbc c l =>
      simp only [exec_misc] at h
      obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
      cases t with
      | true =>
        obtain ⟨b,pos,hl,pc,o,rfl,all⟩ := jumps_at h
        refine .inr ⟨l,b,pos,hl,pc,o,fun f' b' o pos' hl' => ?_⟩
        simp only [exec_instr,none,exec_misc,eval_testcond_at,ht]
        exact all f' b' o pos' hl'
      | false =>
        cases h
        refine .inl ⟨by simp [nextinstr], fun f v => ?_⟩
        simp only [exec_instr,none,exec_misc,eval_testcond_at,ht,nextinstr_at]
        rfl
    case Pbtbl r tbl =>
      simp only [exec_misc] at h
      cases hr : rs (IR r) <;> simp only [hr] at h <;> try contradiction
      next n =>
      obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,pos,hp,pc,o,rfl,all⟩ := jumps_at h
      refine .inr ⟨l,b,pos,hp,pc,by simpa using o,fun f' b' o pos' hl' => ?_⟩
      simp only [exec_instr,none,exec_misc,at_ir,hr,hl,set_at_ir,Option.bind_eq_bind,Option.bind_some]
      exact all f' b' o pos' hl'

end LCC.ARM.Asm
