/-
  Asmgen writes the code of each Mach instruction in front of code it does
  not inspect. The instructions in front are plain, except for calls,
  branches, labels, frames and builtins, which are treated one by one.
-/
import LCC.AArch64.Asmgen
import LCC.AArch64.ExpandRun

namespace LCC.AArch64.Expand
open Asm Asmgen

/-- `G` puts fixed plain instructions in front of its argument. -/
def Prefix (G : Code → Code) : Prop :=
  ∃ pre, (∀ i ∈ pre, plain i = true) ∧ ∀ k, G k = pre ++ k

/-- The same for translations that can fail. -/
def Emits (F : Code → Res Code) : Prop :=
  ∀ k ac, F k = .ok ac →
    ∃ pre, ac = pre ++ k ∧ (∀ i ∈ pre, plain i = true) ∧ ∀ k', F k' = .ok (pre ++ k')

theorem Prefix.id : Prefix (fun k => k) := ⟨[], by simp, fun _ => rfl⟩

theorem Prefix.cons {i : Instruction} {G : Code → Code} (p : plain i = true) (g : Prefix G) :
    Prefix (fun k => i :: G k) := by
  obtain ⟨pre, h, e⟩ := g
  refine ⟨i :: pre, ?_, fun k => by simp only [e]; rfl⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact p
  · exact h j hj

theorem Prefix.comp {G H : Code → Code} (g : Prefix G) (h : Prefix H) :
    Prefix (fun k => G (H k)) := by
  obtain ⟨p, hp, ep⟩ := g
  obtain ⟨q, hq, eq⟩ := h
  refine ⟨p ++ q, ?_, fun k => by simp only [ep, eq, List.append_assoc]⟩
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact hp j hj
  · exact hq j hj

theorem Emits.ok {G : Code → Code} (g : Prefix G) : Emits (fun k => .ok (G k)) := by
  obtain ⟨pre, p, e⟩ := g
  intro k ac h
  cases h
  exact ⟨pre, e k, p, fun k' => by simp only [e]⟩

theorem Emits.error {msg : Errmsg} : Emits (fun _ => .error msg) := by
  intro k ac h
  cases h

theorem Emits.bind {A : Type} {x : Res A} {F : A → Code → Res Code} (h : ∀ a, Emits (F a)) :
    Emits (fun k => Res.bind x (fun a => F a k)) := by
  cases x with
  | ok a => exact h a
  | error msg => exact .error

theorem Emits.comp {F : Code → Res Code} {G : Code → Code} (f : Emits F) (g : Prefix G) :
    Emits (fun k => F (G k)) := by
  obtain ⟨q, hq, eq⟩ := g
  intro k ac h
  obtain ⟨p, e, hp, all⟩ := f _ _ h
  refine ⟨p ++ q, by rw [e, eq, List.append_assoc], ?_, fun k' => ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact hp j hj
    · exact hq j hj
  · show F (G k') = _
    rw [all, eq, List.append_assoc]

theorem prefix_loadimm_k (sz : Isize) (rd : Ireg) (neg : Bool) (fs : List Fragment) :
    Prefix (loadimm_k sz rd neg fs) := by
  induction fs with
  | nil => exact .id
  | cons f fs ih => exact .cons rfl ih

theorem prefix_loadimm {w : Nat} (sz : Isize) (rd : Ireg) (n : BitVec w) : Prefix (loadimm sz rd n) := by
  have plan : ∀ neg fs, Prefix (loadimm_plan sz rd neg fs) := by
    intro neg fs
    cases fs with
    | nil => exact .cons (by cases neg <;> rfl) .id
    | cons f fs => exact .cons (by cases neg <;> rfl) (prefix_loadimm_k _ _ _ _)
  unfold loadimm
  dsimp only
  split <;> exact plan _ _

theorem prefix_loadimm32 (rd : Ireg) (n : Int32) : Prefix (loadimm32 rd n) := by
  unfold loadimm32
  split
  · exact .cons rfl .id
  · exact prefix_loadimm _ _ _

theorem prefix_loadimm64 (rd : Ireg) (n : Int64) : Prefix (loadimm64 rd n) := by
  unfold loadimm64
  split
  · exact .cons rfl .id
  · exact prefix_loadimm _ _ _

/-- Close goals about fixed prefixes. -/
macro "prefix_tac" : tactic => `(tactic|
  repeat first
    | exact Prefix.id
    | exact prefix_loadimm32 _ _
    | exact prefix_loadimm64 _ _
    | refine Prefix.cons (by rfl) ?_
    | refine Prefix.comp (prefix_loadimm32 _ _) ?_
    | refine Prefix.comp (prefix_loadimm64 _ _) ?_
    | split)

theorem prefix_addimm_aux {ins : Iregsp → Iregsp → Int → Instruction} {rd r1 : Iregsp} {n : Int}
    (h : ∀ a b c, a = rd → plain (ins a b c) = true) : Prefix (addimm_aux ins rd r1 n) := by
  unfold addimm_aux
  dsimp only
  split
  · exact .cons (h _ _ _ rfl) .id
  · split
    · exact .cons (h _ _ _ rfl) .id
    · exact .cons (h _ _ _ rfl) (.cons (h _ _ _ rfl) .id)

theorem prefix_addimm32 (rd r1 : Ireg) (n : Int32) : Prefix (addimm32 rd r1 n) := by
  unfold addimm32
  dsimp only
  split
  · exact prefix_addimm_aux (by rintro _ _ _ rfl; rfl)
  · split
    · exact prefix_addimm_aux (by rintro _ _ _ rfl; rfl)
    · prefix_tac

theorem prefix_addimm64 (rd : Ireg) (r1 : Iregsp) (n : Int64) : Prefix (addimm64 rd r1 n) := by
  unfold addimm64
  dsimp only
  split
  · exact prefix_addimm_aux (by rintro _ _ _ rfl; rfl)
  · split
    · exact prefix_addimm_aux (by rintro _ _ _ rfl; rfl)
    · prefix_tac

theorem prefix_logicalimm32 {imm reg} (rd r1 : Ireg) (n : Int32)
    (hi : ∀ a b c, plain (imm a b c) = true) (hr : ∀ a b c d, plain (reg a b c d) = true) :
    Prefix (logicalimm32 imm reg rd r1 n) := by
  unfold logicalimm32
  split
  · exact .cons (hi _ _ _) .id
  · exact .comp (prefix_loadimm32 _ _) (.cons (hr _ _ _ _) .id)

theorem prefix_logicalimm64 {imm reg} (rd r1 : Ireg) (n : Int64)
    (hi : ∀ a b c, plain (imm a b c) = true) (hr : ∀ a b c d, plain (reg a b c d) = true) :
    Prefix (logicalimm64 imm reg rd r1 n) := by
  unfold logicalimm64
  split
  · exact .cons (hi _ _ _) .id
  · exact .comp (prefix_loadimm64 _ _) (.cons (hr _ _ _ _) .id)

theorem prefix_move_extended_base (rd r1 : Ireg) (ex : Extension) :
    Prefix (move_extended_base rd r1 ex) := by
  cases ex <;> exact .cons rfl .id

theorem prefix_move_extended (rd r1 : Ireg) (ex : Extension) (a : Int32) :
    Prefix (move_extended rd r1 ex a) := by
  unfold move_extended
  split
  · exact prefix_move_extended_base _ _ _
  · exact .comp (prefix_move_extended_base _ _ _) (.cons rfl .id)

theorem prefix_arith_extended {ext reg} (rd r1 r2 : Ireg) (ex : Extension) (a : Int32)
    (he : ∀ r b c d, plain (ext (.RR1 r) b c d) = true) (hr : ∀ a b c d, plain (reg a b c d) = true) :
    Prefix (arith_extended ext reg rd r1 r2 ex a) := by
  unfold arith_extended
  split
  · exact .cons (he _ _ _ _) .id
  · exact .comp (prefix_move_extended_base _ _ _) (.cons (hr _ _ _ _) .id)

theorem prefix_shrx32 (rd r1 : Ireg) (n : Int32) : Prefix (shrx32 rd r1 n) := by
  unfold shrx32
  prefix_tac

theorem prefix_shrx64 (rd r1 : Ireg) (n : Int32) : Prefix (shrx64 rd r1 n) := by
  unfold shrx64
  prefix_tac

theorem prefix_loadsymbol (reloc : Ident → Bool) (rd : Ireg) (id : Ident) (ofs : Ptrofs) :
    Prefix (loadsymbol reloc rd id ofs) := by
  unfold loadsymbol
  split
  · split
    · exact .cons rfl .id
    · exact .cons rfl (prefix_addimm64 _ _ _)
  · exact .cons rfl (.cons rfl .id)

/-- Break up a translation into its register checks and its output. -/
macro "emits_tac" : tactic => `(tactic|
  repeat first
    | exact Emits.error
    | exact Emits.ok (prefix_loadimm32 _ _)
    | exact Emits.ok (prefix_loadimm64 _ _)
    | exact Emits.ok (prefix_loadsymbol _ _ _ _)
    | exact Emits.ok (prefix_addimm32 _ _ _)
    | exact Emits.ok (prefix_addimm64 _ _ _)
    | exact Emits.ok (prefix_logicalimm32 _ _ _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
    | exact Emits.ok (prefix_logicalimm64 _ _ _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl))
    | exact Emits.ok (prefix_shrx32 _ _ _)
    | exact Emits.ok (prefix_shrx64 _ _ _)
    | exact Emits.ok (prefix_move_extended _ _ _ _)
    | exact Emits.ok (prefix_arith_extended _ _ _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl))
    | refine Emits.bind (fun _ => ?_)
    | refine Emits.ok (Prefix.cons (by rfl) Prefix.id)
    | refine Emits.ok ?_
    | refine Prefix.cons (by rfl) ?_
    | exact Prefix.id
    | refine Prefix.comp (prefix_loadimm32 _ _) ?_
    | refine Prefix.comp (prefix_loadimm64 _ _) ?_
    | split)

set_option maxHeartbeats 2000000 in
theorem emits_cond (c : Condition) (args : List Mreg) : Emits (transl_cond c args) := by
  cases c <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, args⟩⟩⟩ <;>
    (unfold transl_cond; simp only [Res.bind_def, Res.pure_def]; emits_tac)

/-! ## Memory accesses -/

theorem prefix_indexed {ins : Asm.Addressing → Instruction} (h : ∀ a, plain (ins a) = true)
    (sz : Int) (base : Iregsp) (ofs : Ptrofs) : Prefix (indexed_memory_access ins sz base ofs) := by
  unfold indexed_memory_access
  dsimp only
  split
  · exact .cons (h _) .id
  · exact .comp (prefix_loadimm64 _ _) (.cons (h _) .id)

theorem emits_addressing (syms : Symbols) (sz : Int) (addr : AArch64.Addressing) (args : List Mreg)
    {ins : Asm.Addressing → Instruction} (h : ∀ a, plain (ins a) = true) :
    Emits (transl_addressing syms sz addr args ins) := by
  have one : ∀ a, Prefix (fun k => ins a :: k) := fun a => .cons (h a) .id
  unfold transl_addressing
  simp only [Res.bind_def, Res.pure_def, Res.assertionFailed]
  split
  · refine .bind fun r => ?_
    split
    · exact .ok (one _)
    · exact .ok (.comp (prefix_loadimm64 _ _) (one _))
  · exact .bind fun _ => .bind fun _ => .ok (one _)
  · refine .bind fun _ => .bind fun _ => ?_
    split
    · exact .ok (one _)
    · split
      · exact .ok (one _)
      · exact .ok (.cons rfl (one _))
  · refine .bind fun _ => .bind fun _ => ?_
    split
    · exact .ok (one _)
    · exact .ok (.comp (prefix_arith_extended _ _ _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)) (one _))
  · split
    · exact .error
    · split
      · exact .ok (.cons rfl (one _))
      · exact .ok (.comp (prefix_loadsymbol _ _ _ _) (one _))
  · exact .ok (prefix_indexed h _ _ _)
  · exact .error

theorem emits_load (syms : Symbols) (chunk : MemoryChunk) (addr : AArch64.Addressing)
    (args : List Mreg) (dst : Mreg) : Emits (transl_load syms chunk addr args dst) := by
  cases chunk <;> first
    | exact .bind (fun _ => emits_addressing _ _ _ _ (fun _ => rfl))
    | exact .error

theorem emits_store (syms : Symbols) (chunk : MemoryChunk) (addr : AArch64.Addressing)
    (args : List Mreg) (src : Mreg) : Emits (transl_store syms chunk addr args src) := by
  cases chunk <;> first
    | exact .bind (fun _ => emits_addressing _ _ _ _ (fun _ => rfl))
    | exact .error

theorem emits_loadind (base : Iregsp) (ofs : Ptrofs) (ty : Typ) (dst : Mreg) :
    Emits (loadind base ofs ty dst) := by
  unfold loadind
  dsimp only
  split <;> first
    | exact .ok (prefix_indexed (fun _ => rfl) _ _ _)
    | exact .error

theorem emits_storeind (src : Mreg) (base : Iregsp) (ofs : Ptrofs) (ty : Typ) :
    Emits (storeind src base ofs ty) := by
  unfold storeind
  dsimp only
  split <;> first
    | exact .ok (prefix_indexed (fun _ => rfl) _ _ _)
    | exact .error

theorem prefix_loadptr (base : Iregsp) (ofs : Ptrofs) (dst : Ireg) : Prefix (loadptr base ofs dst) :=
  prefix_indexed (fun _ => rfl) _ _ _

theorem emits_getparam (syms : Symbols) (f : Mach.Function) (ofs : Ptrofs) (ty : Typ) (dst : Mreg)
    (before : Bool) : Emits (transl_instr syms f (.Mgetparam ofs ty dst) before) := by
  have arg := emits_loadind (.RR1 .X15) ofs ty dst
  cases before with
  | true =>
    intro k ac h
    simp only [transl_instr, Res.bind_def, Res.pure_def, if_true] at h
    cases hl : loadind (.RR1 .X15) ofs ty dst k <;> simp only [hl, Res.bind] at h <;> try contradiction
    cases h
    obtain ⟨pre, e, p, all⟩ := arg _ _ hl
    refine ⟨pre, e, p, fun k' => ?_⟩
    simp only [transl_instr, Res.bind_def, Res.pure_def, if_true, all, Res.bind]
  | false =>
    obtain ⟨q, hq, eq⟩ := prefix_loadptr .XSP f.fn_link_ofs .X15
    intro k ac h
    simp only [transl_instr, Res.bind_def, Res.pure_def, Bool.false_eq_true, if_false] at h
    cases hl : loadind (.RR1 .X15) ofs ty dst k <;> simp only [hl, Res.bind] at h <;> try contradiction
    cases h
    obtain ⟨pre, e, p, all⟩ := arg _ _ hl
    refine ⟨q ++ pre, by rw [eq, e, List.append_assoc], ?_, fun k' => ?_⟩
    · intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hq j hj
      · exact p j hj
    · simp only [transl_instr, Res.bind_def, Res.pure_def, Bool.false_eq_true, if_false, all, Res.bind,
        eq, List.append_assoc]

end LCC.AArch64.Expand
