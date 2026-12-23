/- Where the instructions of a function are after expansion. -/
import LCC.ARM.AsmPosition

namespace LCC.ARM.Expanded
open Asm Asmexpand Preg Asmgen

/-! ## Plain instructions in an expanded function -/

theorem exec_plain {cfg : Config} {ge : Symbols} {f : Function} {i : Instruction} {r : Regs} {m m' : Mem}
    {rs' : Regset} (hp : plain i = true) (h : exec_instr cfg ge f i r.rs m = some ⟨rs',m'⟩) :
    ∃ odd, exec cfg ge f i ⟨r,m⟩ = some ⟨⟨rs',odd⟩,m'⟩ := by
  have go : r.move i = none → frames i = false → exec_expanded cfg f i r.rs m = none →
      ∃ odd, exec cfg ge f i ⟨r,m⟩ = some ⟨⟨rs',odd⟩,m'⟩ := by
    intro a b c
    simp only [exec,a,b,c,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.pure_def]
    rw [show (none : Option Asm.State).orElse (fun _ => exec_instr cfg ge f i r.rs m) = some ⟨rs',m'⟩ from h]
    simp only [Option.bind_some]
    split <;> exact ⟨_,rfl⟩
  cases i <;> first
    | (cases hp; done)
    | exact go rfl rfl rfl
    | (cases h; exact ⟨_,rfl⟩)
    | (cases h; done)

/-! ## Expansion without new labels -/

/-- The expansion of this instruction has no labels of its own. -/
def simple : Instruction → Bool
  | .Pbuiltin ef .. => kept ef
  | _ => true

abbrev expansion (cfg : Config) (sg : Signature) (c : Code) : Res Code := expand_code cfg sg c 0 .xH

variable {cfg : Config} {sg : Signature} {i : Instruction} {c k x y a : Code} {l : Pos}

theorem expand_one (h : simple i = true) (st : Int32) (l : Pos) :
    expand_instruction cfg sg st l i = expand_instruction cfg sg 0 .xH i := by
  cases i <;> try rfl
  next ef args res => cases ef <;> first | rfl | cases h

theorem expand_any (h : ∀ i ∈ c, simple i = true) (st : Int32) (l : Pos) :
    expand_code cfg sg c st l = expansion cfg sg c := by
  suffices ∀ st l st' l', expand_code cfg sg c st l = expand_code cfg sg c st' l' from this ..
  induction c with
  | nil => intros; rfl
  | cons i c ih =>
    intro st l st' l'
    simp only [expand_code]
    rw [expand_one (h i (by simp)) st l,expand_one (h i (by simp)) st' l',
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem expansion_cons (h : ∀ j ∈ i :: c, simple j = true) :
    expansion cfg sg (i :: c) = do
      let a ← expand_instruction cfg sg 0 .xH i
      let k ← expansion cfg sg c
      return a ++ k := by
  simp only [expansion,expand_code]
  rw [expand_any (fun j hj => h j (List.mem_cons_of_mem _ hj))]

@[simp] theorem expansion_nil : expansion cfg sg [] = .ok [] := rfl

theorem expansion_append (h : ∀ j ∈ x ++ y, simple j = true) (e : expansion cfg sg (x ++ y) = .ok k) :
    ∃ a b, expansion cfg sg x = .ok a ∧ expansion cfg sg y = .ok b ∧ k = a ++ b := by
  induction x generalizing k with
  | nil => exact ⟨[],k,rfl,e,rfl⟩
  | cons i x ih =>
    change ∀ j ∈ i :: (x ++ y), simple j = true at h
    change expansion cfg sg (i :: (x ++ y)) = .ok k at e
    rw [expansion_cons h] at e
    obtain ⟨p,hp,e⟩ := Res.bind_inversion e
    obtain ⟨q,hq,e⟩ := Res.bind_inversion e
    cases e
    obtain ⟨a,b,ha,hb,rfl⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) hq
    refine ⟨p++a,b,?_,hb,(List.append_assoc ..).symm⟩
    rw [expansion_cons (fun j hj => h j (by
      rcases List.mem_cons.mp hj with rfl|hj
      · simp
      · simp [hj])),hp]
    simp [ha]

/-- The position in the expanded function of the instruction at `n`. -/
def place (cfg : Config) (f : Function) (n : Nat) : Nat :=
  (fixup_arguments cfg .incoming f.fn_sig).length +
    match expansion cfg f.fn_sig (f.fn_code.take n) with
    | .ok a => a.length
    | .error _ => 0

structure Layout (cfg : Config) (f xf : Function) : Prop where
  simple : ∀ i ∈ f.fn_code, Expanded.simple i = true
  expand : expand_function cfg f = .ok xf
  small : (xf.fn_code.length : Int) ≤ I32.max_unsigned

namespace Layout

variable {f xf : Function} {n : Nat}

theorem split (L : Layout cfg f xf) (e : f.fn_code = x ++ y) :
    ∃ a b, expansion cfg f.fn_sig x = .ok a ∧ expansion cfg f.fn_sig y = .ok b ∧
      xf.fn_code = fixup_arguments cfg .incoming f.fn_sig ++ a ++ b := by
  obtain ⟨_,body,hb,hc⟩ := expand_function_inv L.expand
  rw [expand_any L.simple,e] at hb
  obtain ⟨a,b,ha,hy,rfl⟩ := expansion_append (e ▸ L.simple) hb
  exact ⟨a,b,ha,hy,by rw [hc,List.append_assoc]⟩

theorem sig (L : Layout cfg f xf) : xf.fn_sig = f.fn_sig := (expand_function_inv L.expand).1

/-- The code after `place n` is the expansion of the code after `n`. -/
theorem code (L : Layout cfg f xf) (n : Nat) :
    ∃ b, expansion cfg f.fn_sig (f.fn_code.drop n) = .ok b ∧ place cfg f n ≤ xf.fn_code.length ∧
      xf.fn_code.drop (place cfg f n) = b := by
  obtain ⟨a,b,ha,hb,hc⟩ := L.split (List.take_append_drop n _).symm
  have len : place cfg f n = (fixup_arguments cfg .incoming f.fn_sig ++ a).length := by
    simp [place,ha]
  refine ⟨b,hb,?_,?_⟩
  · rw [hc,len]; simp
  · rw [hc,len,List.drop_left]

theorem start (L : Layout cfg f xf) :
    ∃ b, expansion cfg f.fn_sig f.fn_code = .ok b ∧
      xf.fn_code = fixup_arguments cfg .incoming f.fn_sig ++ b ∧
      place cfg f 0 = (fixup_arguments cfg .incoming f.fn_sig).length := by
  obtain ⟨a,b,ha,hb,hc⟩ := L.split (x := []) rfl
  cases ha
  exact ⟨b,hb,by simpa using hc,by simp [place]⟩

private theorem take_next (h : f.fn_code.drop n = i :: k) : f.fn_code.take (n+1) = f.fn_code.take n ++ [i] := by
  have lt : n < f.fn_code.length := by
    have := congrArg List.length h
    simp at this; omega
  rw [List.drop_eq_getElem_cons lt] at h
  rw [List.take_succ_eq_append_getElem lt,(List.cons.inj h).1]

theorem next (L : Layout cfg f xf) (h : f.fn_code.drop n = i :: k)
    (e : expand_instruction cfg f.fn_sig 0 .xH i = .ok a) :
    place cfg f (n+1) = place cfg f n + a.length := by
  have t := take_next h
  have s : ∀ j ∈ f.fn_code.take n ++ [i], Expanded.simple j = true :=
    fun j hj => L.simple j (List.mem_of_mem_take (t ▸ hj))
  obtain ⟨p,_,hp,_,_⟩ := L.split (List.take_append_drop (n+1) _).symm
  rw [t] at hp
  obtain ⟨b,q,hb,hq,rfl⟩ := expansion_append s hp
  have eq : q = a := by
    rw [expansion_cons (fun j hj => s j (by simp at hj ⊢; exact .inr hj)),e] at hq
    simp only [expansion_nil,Res.bind_def,Res.bind,Res.pure_def,List.append_nil,Res.ok.injEq] at hq
    exact hq.symm
  subst eq
  simp [place,t,hp,hb,Nat.add_assoc]

/-- The expansion of the instruction at `n`, in place. -/
theorem head (L : Layout cfg f xf) (h : f.fn_code.drop n = i :: k) :
    ∃ a, expand_instruction cfg f.fn_sig 0 .xH i = .ok a ∧
      xf.fn_code.drop (place cfg f n) = a ++ xf.fn_code.drop (place cfg f (n+1)) := by
  obtain ⟨b,hb,_,hd⟩ := L.code n
  have s : ∀ j ∈ i :: k, Expanded.simple j = true := fun j hj => L.simple j (List.mem_of_mem_drop (h ▸ hj))
  rw [h,expansion_cons s] at hb
  obtain ⟨a,ha,hb⟩ := Res.bind_inversion hb
  obtain ⟨q,hq,hb⟩ := Res.bind_inversion hb
  cases hb
  refine ⟨a,ha,?_⟩
  rw [L.next h ha,← List.drop_drop,hd,List.drop_left]

end Layout

/-! ## Labels -/

private theorem label_inv {q : Nat} : ∀ {c : Code} {p : Nat}, label_pos l p c = some q →
    ∃ x y, c = x ++ .Plabel l :: y ∧ q = p + x.length + 1 ∧ .Plabel l ∉ x := by
  intro c
  induction c with
  | nil => intro p h; cases h
  | cons i c ih =>
    intro p h
    have skip : label_pos l (p+1) c = some q → i ≠ .Plabel l →
        ∃ x y, i :: c = x ++ .Plabel l :: y ∧ q = p + x.length + 1 ∧ .Plabel l ∉ x := by
      intro h ne
      obtain ⟨x,y,rfl,rfl,n⟩ := ih h
      exact ⟨i::x,y,rfl,by simp; omega,by simp [Ne.symm ne,n]⟩
    cases i <;> simp only [label_pos] at h <;> try exact skip h (by simp)
    next l' =>
    split at h
    next e => cases h; subst e; exact ⟨[],c,rfl,rfl,by simp⟩
    next e => exact skip h (by simp [Ne.symm e])

private theorem label_found : ∀ {x y : Code} {p : Nat}, .Plabel l ∉ x →
    label_pos l p (x ++ .Plabel l :: y) = some (p + x.length + 1) := by
  intro x
  induction x with
  | nil => intro y p _; simp [label_pos]
  | cons i x ih =>
    intro y p h
    simp only [List.mem_cons,not_or] at h
    have : label_pos l p (i :: (x ++ .Plabel l :: y)) = label_pos l (p+1) (x ++ .Plabel l :: y) := by
      cases i <;> simp only [label_pos]
      next l' => rw [if_neg (fun e => h.1 (by rw [e]))]
    rw [List.cons_append,this,ih h.2]
    simp; omega

private theorem of_nolabel {k c : Code} (h : NoLabel k c) (n : .Plabel l ∉ k) : .Plabel l ∉ c := by
  induction h with
  | refl => exact n
  | cons hi _ ih =>
    simp only [List.mem_cons,not_or]
    exact ⟨fun e => by (subst e; cases hi),ih⟩

private theorem immediate_nolabel {d s : Ireg} {n : Int32} : .Plabel l ∉ addImmediate cfg d s n := by
  unfold addImmediate
  split
  · simp
  · exact of_nolabel nolabel_addimm (by simp)

theorem copies_nolabel {dir : Direction} {xs : List Copy} : .Plabel l ∉ emitCopies dir xs := by
  intro h
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  cases a <;> cases dir <;> simp only [Copy.emit] at h <;> (try split at h) <;> simp at h

private theorem allocate_nolabel {sz : Int} {ofs : Ptrofs} (h : allocate cfg sg sz ofs = .ok a) :
    .Plabel l ∉ a := by
  unfold allocate at h
  split at h <;> try contradiction
  cases h
  have := @immediate_nolabel cfg l .IR13 .IR13
  split <;> split <;> simp [this]

private theorem release_nolabel {sz : Int} {ofs : Ptrofs} (h : release cfg sg sz ofs = .ok a) :
    .Plabel l ∉ a := by
  unfold release at h
  split at h <;> try contradiction
  dsimp only at h
  have := @immediate_nolabel cfg l .IR13 .IR13
  split at h
  · cases h; exact this
  split at h <;> cases h <;> simp [this]

private theorem expand_label (hs : simple i = true) (h : expand_instruction cfg sg 0 .xH i = .ok a)
    (m : .Plabel l ∈ a) : i = .Plabel l := by
  have single : Res.ok [i] = Res.ok a → i = .Plabel l := by
    intro e; cases e; simpa using (List.mem_singleton.mp m).symm
  have c := @copies_nolabel l
  cases i <;> try exact single h
  case Pallocframe => exact (allocate_nolabel h m).elim
  case Pfreeframe => exact (release_nolabel h m).elim
  case Pbuiltin ef args res =>
    cases ef <;> first | exact single h | cases hs
  case Pbsymb => cases h; simp [fixup_arguments,c] at m
  case Pbreg r s => cases h; revert m; split <;> simp [fixup_arguments,fixup_result,c]
  case Pblreg => cases h; simp [fixup_arguments,fixup_result,c] at m
  case Pblsymb => cases h; simp [fixup_arguments,fixup_result,c] at m

private theorem expansion_label (hs : ∀ j ∈ x, simple j = true) (h : expansion cfg sg x = .ok a)
    (m : .Plabel l ∈ a) : .Plabel l ∈ x := by
  induction x generalizing a with
  | nil => cases h; cases m
  | cons i x ih =>
    rw [expansion_cons hs] at h
    obtain ⟨p,hp,h⟩ := Res.bind_inversion h
    obtain ⟨q,hq,h⟩ := Res.bind_inversion h
    cases h
    rcases List.mem_append.mp m with m|m
    · rw [expand_label (hs i (by simp)) hp m]; simp
    · exact List.mem_cons_of_mem _ (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) hq m)

theorem Layout.label {f xf : Function} {n : Nat} (L : Layout cfg f xf)
    (h : label_pos l 0 f.fn_code = some n) :
    label_pos l 0 xf.fn_code = some (place cfg f n) ∧ n ≤ f.fn_code.length := by
  obtain ⟨x,y,e,rfl,no⟩ := label_inv h
  obtain ⟨a,b,ha,hb,hc⟩ := L.split e
  have d : f.fn_code.drop x.length = .Plabel l :: y := by rw [e,List.drop_left]
  have sy : ∀ j ∈ .Plabel l :: y, Expanded.simple j = true := fun j hj => L.simple j (by rw [e]; simp [hj])
  rw [expansion_cons sy] at hb
  obtain ⟨p,hp,hb⟩ := Res.bind_inversion hb
  obtain ⟨q,hq,hb⟩ := Res.bind_inversion hb
  cases hb
  cases hp
  have pl : place cfg f x.length = (fixup_arguments cfg .incoming f.fn_sig ++ a).length := by
    simp [place,e,ha]
  constructor
  · rw [hc,show [Instruction.Plabel l] ++ q = .Plabel l :: q from rfl,label_found,
      show 0 + x.length + 1 = x.length + 1 by omega,L.next d rfl,pl]
    · rw [Nat.zero_add]; rfl
    · intro m
      rcases List.mem_append.mp m with m|m
      · exact copies_nolabel m
      · exact no (expansion_label (fun j hj => L.simple j (by rw [e]; simp [hj])) ha m)
  · rw [e]; simp

end LCC.ARM.Expanded
