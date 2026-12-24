/- Preservation of label lookup and computed jumps. -/
import LCC.ARM.CodeTail

namespace LCC.ARM.Asmgen

open Asm Asm.Preg Asm.Ireg Asm.Instruction

/-- A witness that the first matching label has the specified continuation. -/
inductive LabelAt (l : Pos) (k : Asm.Code) : Asm.Code → Prop where
  | here : LabelAt l k (Plabel l :: k)
  | there {i c} (ne : i ≠ Plabel l) (rest : LabelAt l k c) : LabelAt l k (i :: c)

variable {l : Pos} {k tc : Asm.Code} {cfg : Config}
  {ge : Mach.genv} {te : Genv Asm.Fundef} {s : List Mach.Stackframe}
  {f : Mach.Function} {tf : Asm.Function} {fb : Block} {ms : Mach.regset} {rs : Regset}
  {sp : Val} {c c' : Mach.Code} {m : Mem}

theorem LabelAt.extend {out : Asm.Code} (h : LabelAt l k tc) (pre : NoLabel tc out) :
    LabelAt l k out := by
  induction pre with
  | refl => exact h
  | cons hi _ ih =>
    refine .there ?_ ih
    intro eq
    rw [eq] at hi
    contradiction

theorem label_pos_other {i : Asm.Instruction} (h : i ≠ Plabel l)
    (p : Nat) (tail : Asm.Code) : label_pos l p (i :: tail) = label_pos l (p+1) tail := by
  cases i <;> try rfl
  next id =>
    rw [label_pos, if_neg]
    exact fun e => h (congrArg Plabel e.symm)

theorem LabelAt.position (h : LabelAt l k tc) (p : Nat) :
    ∃ n, n ≤ tc.length ∧ tc.drop n = k ∧ label_pos l p tc = some (p+n) := by
  induction h generalizing p with
  | here => exact ⟨1, Nat.succ_pos _, rfl, by simp [label_pos]⟩
  | there ne _ ih =>
    obtain ⟨n,le,dr,atp⟩ := ih (p+1)
    refine ⟨n+1, Nat.succ_le_succ le, dr, ?_⟩
    rw [label_pos_other ne, atp, show p+1+n = p+(n+1) by omega]

theorem transl_find_label {ep : Bool}
    (h : Mach.find_label l c = some c') (tr : transl_code cfg f c ep = .ok tc) :
    ∃ k, transl_code cfg f c' false = .ok k ∧ LabelAt l k tc := by
  induction c generalizing ep tc with
  | nil => contradiction
  | cons i tail ih =>
    rw [transl_code] at tr
    obtain ⟨out,ht,gen⟩ := Res.bind_inversion tr
    rw [Mach.find_label] at h
    split at h
    next yes =>
      have eq := Mach.is_label_correct l i
      rw [if_pos yes] at eq
      subst i
      cases h
      change Res.ok (Plabel l :: out) = _ at gen
      cases gen
      exact ⟨out,ht,.here⟩
    next no =>
      obtain ⟨k,hk,lab⟩ := ih h ht
      refine ⟨k,hk,?_⟩
      rcases transl_instr_labels gen with pre | ⟨id, rfl, rfl⟩
      · exact lab.extend pre
      · apply LabelAt.there _ lab
        intro he
        cases he
        simp [Mach.is_label] at no

theorem find_label_preserved (h : Mach.find_label l f.fn_code = some c')
    (tr : transf_function cfg f = .ok tf) :
    ∃ k, transl_code cfg f c' false = .ok k ∧ LabelAt l k tf.fn_code := by
  obtain ⟨body,hb,prefixCode⟩ := transf_function_tail tr
  obtain ⟨k,hk,hl⟩ := transl_find_label h hb
  exact ⟨k,hk,hl.extend prefixCode⟩

theorem goto_label_correct (stack : MatchStack cfg ge s)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (tr : transf_function cfg f = .ok tf) (atc : AtCode te fb tf rs tc)
    (ag : Agree ms sp rs) (h : Mach.find_label l f.fn_code = some c') (m : Mem) :
    ∃ out, goto_label tf l rs m = some ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp c' ms m) ⟨out,m⟩ := by
  obtain ⟨k,hk,hl⟩ := find_label_preserved h tr
  obtain ⟨n,le,dr,pos⟩ := hl.position 0
  obtain ⟨ofs,pc,found,size,_⟩ := atc
  have len : (I32.repr (n : Int)).toNat = n := by
    change (BitVec.ofInt 32 (↑n)).toNat = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    unfold I32.max_unsigned at size
    omega
  refine ⟨set rs PC (Vptr fb (I32.repr n)), ?_, .state stack find tr hk
    ⟨I32.repr n, rfl, found, size, len.symm ▸ le, by rw [len, dr]⟩
    ⟨ag.stack, ?_⟩ (by simp)⟩
  · simp [goto_label, pos, pc]
  · intro r
    rw [set_other _ _ _ _ (preg_of_data r).1]
    exact ag.data r

theorem exec_Mgoto (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mgoto l :: c) ms m) ⟨rs,m⟩)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (lookup : Mach.find_label l f.fn_code = some c') :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp c' ms m) ⟨out,m⟩ := by
  cases hm with
  | state stack hf tr body pc ag _ =>
    rw [find] at hf
    cases hf
    rw [transl_code] at body
    obtain ⟨k,_,gen⟩ := Res.bind_inversion body
    change Res.ok (Pb l :: k) = _ at gen
    cases gen
    obtain ⟨out,jump,mt⟩ := goto_label_correct stack find tr pc ag lookup m
    exact ⟨out, .cons (pc.calm m rfl) (pc.step (cfg := cfg) jump ext) (.refl _), mt⟩

theorem exec_Mjumptable {r : Mreg} {n : Int32} {tbl : List Pos} (ext : ExternalCall)
    (hm : Match cfg ge te (.State s fb sp (.Mjumptable r tbl :: c) ms m) ⟨rs,m⟩)
    (arg : ms r = Vint n) (idx : tbl[n.toNat]? = some l)
    (find : ge.find_funct_ptr fb = some (.Internal f))
    (lookup : Mach.find_label l f.fn_code = some c') :
    ∃ out, QuietProgress cfg te ext ⟨rs,m⟩ ⟨out,m⟩ ∧
      Match cfg ge te (.State s fb sp c' ms m) ⟨out,m⟩ := by
  cases hm with
  | @state _ _ _ _ _ _ _ _ tf _ ep stack hf tr body pc ag _ =>
    rw [find] at hf
    cases hf
    rw [transl_code] at body
    obtain ⟨k,_,gen⟩ := Res.bind_inversion body
    simp only [transl_instr] at gen
    obtain ⟨i,hi,e⟩ := Res.bind_inversion gen
    cases e
    have h := ag.data r
    rw [arg, ireg_of_ok hi] at h
    have val : rs (IR i) = Vint n := (h.resolve_left (by simp)).symm
    let mid := set rs (IR RA) Vundef
    have pc' : AtCode te fb tf mid (Pbtbl i tbl :: k) := by
      obtain ⟨ofs,hpc,rest⟩ := pc
      exact ⟨ofs,hpc,rest⟩
    have ag' : Agree ms sp mid := by
      refine ⟨ag.stack, ?_⟩
      intro t
      unfold mid
      rw [set_other _ _ _ _ (preg_of_data t).2.2.1]
      exact ag.data t
    obtain ⟨out,jump,mt⟩ := goto_label_correct stack find tr pc' ag' lookup m
    have step : exec_instr cfg te.symbols tf (Pbtbl i tbl) rs m = some ⟨out,m⟩ := by
      change exec_misc cfg te.symbols tf (Pbtbl i tbl) rs m = _
      simp only [exec_misc, val, idx]
      exact jump
    exact ⟨out, .cons (pc.calm m rfl) (pc.step (cfg := cfg) step ext) (.refl _), mt⟩

end LCC.ARM.Asmgen
