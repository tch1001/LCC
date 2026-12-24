/- Where the instructions of a function are after expansion. -/
import LCC.ARM.AsmPosition
import LCC.ARM.Inline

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

/-! ## Expansion with fresh labels -/

export Inline (lower lower_code lower_function)

variable {cfg : Config} {sg : Signature} {i : Instruction} {c k x y a : Code} {l lbl : Pos} {n : Nat}

/-- The label for the `n`-th instruction after the one with label `l`. -/
def later (l : Pos) : Nat → Pos
  | 0 => l
  | n+1 => later l.succ.succ n

theorem later_toNat : (later l n).toNat = l.toNat + 2*n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [later,ih,Pos.toNat_succ,Pos.toNat_succ]; omega

theorem later_later {j : Nat} : later (later l n) j = later l (n+j) := by
  induction n generalizing l with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.add_right_comm]; exact ih

theorem lower_append (e : lower_code cfg sg (x ++ y) l = .ok k) :
    ∃ a b, lower_code cfg sg x l = .ok a ∧ lower_code cfg sg y (later l x.length) = .ok b ∧ k = a ++ b := by
  induction x generalizing k l with
  | nil => exact ⟨[],k,rfl,e,rfl⟩
  | cons i x ih =>
    change lower_code cfg sg (i :: (x ++ y)) l = .ok k at e
    obtain ⟨p,hp,e⟩ := Res.bind_inversion e
    obtain ⟨q,hq,e⟩ := Res.bind_inversion e
    cases e
    obtain ⟨a,b,ha,hb,rfl⟩ := ih hq
    refine ⟨p++a,b,?_,hb,(List.append_assoc ..).symm⟩
    simp only [lower_code,hp,ha,Res.bind_def,Res.bind,Res.pure_def]

private theorem lower_snoc (hx : lower_code cfg sg x l = .ok y)
    (ha : lower cfg sg (later l x.length) i = .ok a) : lower_code cfg sg (x ++ [i]) l = .ok (y ++ a) := by
  induction x generalizing l y with
  | nil =>
    cases hx
    simp only [later,List.length_nil] at ha
    simp only [List.nil_append,lower_code,ha,Res.bind_def,Res.bind,Res.pure_def,List.append_nil]
  | cons j x ih =>
    obtain ⟨u,hu,hx⟩ := Res.bind_inversion hx
    obtain ⟨v,hv,hx⟩ := Res.bind_inversion hx
    cases hx
    simp only [List.cons_append,lower_code,hu,ih hv ha,Res.bind_def,Res.bind,Res.pure_def,List.append_assoc]

/-- The label that the instruction at `n` may define. -/
def label_at (f : Function) (n : Nat) : Pos := later (fresh f.fn_code) n

/-- The position in the expanded function of the instruction at `n`. -/
def place (cfg : Config) (f : Function) (n : Nat) : Nat :=
  (fixup_arguments cfg .incoming f.fn_sig).length +
    match lower_code cfg f.fn_sig (f.fn_code.take n) (fresh f.fn_code) with
    | .ok a => a.length
    | .error _ => 0

structure Layout (cfg : Config) (f xf : Function) : Prop where
  expand : lower_function cfg f = .ok xf
  small : (xf.fn_code.length : Int) ≤ I32.max_unsigned

namespace Layout

variable {f xf : Function}

theorem split (L : Layout cfg f xf) (e : f.fn_code = x ++ y) :
    ∃ a b, lower_code cfg f.fn_sig x (fresh f.fn_code) = .ok a ∧
      lower_code cfg f.fn_sig y (label_at f x.length) = .ok b ∧
      xf.fn_code = fixup_arguments cfg .incoming f.fn_sig ++ a ++ b := by
  obtain ⟨body,hb,he⟩ := Res.bind_inversion L.expand
  cases he
  have hb' := hb
  rw [show lower_code cfg f.fn_sig f.fn_code = lower_code cfg f.fn_sig (x ++ y) from by rw [e]] at hb'
  obtain ⟨a,b,ha,hy,rfl⟩ := lower_append hb'
  exact ⟨a,b,ha,hy,(List.append_assoc ..).symm⟩

theorem sig (L : Layout cfg f xf) : xf.fn_sig = f.fn_sig := by
  obtain ⟨body,hb,he⟩ := Res.bind_inversion L.expand
  cases he; rfl

/-- The code after `place n` is the expansion of the code after `n`. -/
theorem code (L : Layout cfg f xf) (n : Nat) (le : n ≤ f.fn_code.length) :
    ∃ b, lower_code cfg f.fn_sig (f.fn_code.drop n) (label_at f n) = .ok b ∧
      place cfg f n ≤ xf.fn_code.length ∧ xf.fn_code.drop (place cfg f n) = b := by
  obtain ⟨a,b,ha,hb,hc⟩ := L.split (List.take_append_drop n _).symm
  have len : place cfg f n = (fixup_arguments cfg .incoming f.fn_sig ++ a).length := by
    simp [place,ha]
  rw [List.length_take,Nat.min_eq_left le] at hb
  refine ⟨b,hb,?_,?_⟩
  · rw [hc,len]; simp
  · rw [hc,len,List.drop_left]

theorem start (L : Layout cfg f xf) :
    ∃ b, lower_code cfg f.fn_sig f.fn_code (fresh f.fn_code) = .ok b ∧
      xf.fn_code = fixup_arguments cfg .incoming f.fn_sig ++ b ∧
      place cfg f 0 = (fixup_arguments cfg .incoming f.fn_sig).length := by
  obtain ⟨a,b,ha,hb,hc⟩ := L.split (x := []) rfl
  cases ha
  exact ⟨b,hb,by simpa using hc,by simp [place,lower_code]⟩

private theorem lt_of (h : f.fn_code.drop n = i :: k) : n < f.fn_code.length := by
  have := congrArg List.length h
  simp at this; omega

private theorem take_next (h : f.fn_code.drop n = i :: k) : f.fn_code.take (n+1) = f.fn_code.take n ++ [i] := by
  have lt := lt_of h
  rw [List.drop_eq_getElem_cons lt] at h
  rw [List.take_succ_eq_append_getElem lt,(List.cons.inj h).1]

/-- The expansion of the instruction at `n`, in place. -/
theorem head (L : Layout cfg f xf) (h : f.fn_code.drop n = i :: k) :
    ∃ a, lower cfg f.fn_sig (label_at f n) i = .ok a ∧
      xf.fn_code.drop (place cfg f n) = a ++ xf.fn_code.drop (place cfg f (n+1)) ∧
      place cfg f (n+1) = place cfg f n + a.length := by
  have lt := lt_of h
  have e : f.fn_code = f.fn_code.take n ++ (i :: k) := by rw [← h,List.take_append_drop]
  obtain ⟨p,q,hp,hq,hc⟩ := L.split e
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at hq
  obtain ⟨a,ha,hq⟩ := Res.bind_inversion hq
  obtain ⟨b,hb,hq⟩ := Res.bind_inversion hq
  cases hq
  have here : place cfg f n = (fixup_arguments cfg .incoming f.fn_sig ++ p).length := by simp [place,hp]
  have next : place cfg f (n+1) = place cfg f n + a.length := by
    have : lower_code cfg f.fn_sig (f.fn_code.take (n+1)) (fresh f.fn_code) = .ok (p ++ a) := by
      rw [take_next h]
      exact lower_snoc hp (by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]; exact ha)
    simp [place,this,hp,Nat.add_assoc]
  refine ⟨a,ha,?_,next⟩
  rw [next,← List.drop_drop,hc,here,List.drop_left,List.drop_left]

theorem bound (L : Layout cfg f xf) (h : f.fn_code.drop n = i :: k) : place cfg f n ≤ xf.fn_code.length :=
  (L.code n (Nat.le_of_lt (lt_of h))).choose_spec.2.1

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

theorem of_nolabel {k c : Code} (h : NoLabel k c) (n : .Plabel l ∉ k) : .Plabel l ∉ c := by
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

private theorem arith_nolabel {b : standard_builtin} {args : List Arg} {res : Result}
    (h : Inline.arith b args res = some a) : .Plabel l ∉ a := by
  have low : ∀ {t : Bool} {r : Ireg} {e : Ireg → Code}, (∀ r, .Plabel l ∉ e r) → .Plabel l ∉ withLow t r e := by
    intro t r e h
    unfold withLow
    split <;> simp [h]
  unfold Inline.arith at h
  split at h <;> (try split at h) <;> cases h <;> first
    | (simp; done)
    | exact low (by simp)

private theorem small_nolabel {al : Nat} {s d : Ireg} {n : Nat} : ∀ {a b : Int32},
    .Plabel l ∉ Inline.smallCopy al s d a b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b
    rw [Inline.smallCopy]
    split
    · simp [ih (n-8) (by omega)]
    split
    · simp [ih (n-4) (by omega)]
    split
    · simp [ih (n-2) (by omega)]
    split
    · simp [ih (n-1) (by omega)]
    · simp

private theorem address_nolabel {ch : MemoryChunk} {e : Arg} {b : Ireg} {o : Int32}
    (h : memAddress cfg ch e = .ok (a,b,o)) : .Plabel l ∉ a := by
  have im := @immediate_nolabel cfg l
  unfold memAddress at h
  dsimp only at h
  split at h <;> (try split at h) <;> cases h <;> simp [im]

private theorem small_arg_nolabel {sz : Int} {t : Ireg} {e : Arg} {b : Ireg} {o : Int32}
    (h : smallArg cfg sz t e = .ok (a,b,o)) : .Plabel l ∉ a := by
  have im := @immediate_nolabel cfg l
  unfold smallArg at h
  split at h <;> (try split at h) <;> cases h <;> simp [im]

theorem large_arg_nolabel {t : Ireg} {e : Arg} (h : largeArg cfg t e = .ok a) : .Plabel l ∉ a := by
  have im := @immediate_nolabel cfg l
  unfold largeArg at h
  split at h <;> cases h
  · split <;> simp
  · exact im

private theorem memcpy_label {sz al : Int} {d s : Arg} (h : Inline.memcpy cfg lbl sz al d s = .ok a)
    (m : .Plabel l ∈ a) : l = lbl := by
  unfold Inline.memcpy at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨⟨a₁,_,_⟩,h₁,h⟩ := Res.bind_inversion h
    obtain ⟨⟨a₂,_,_⟩,h₂,h⟩ := Res.bind_inversion h
    cases h
    simp [small_arg_nolabel h₁,small_arg_nolabel h₂,small_nolabel] at m
  · obtain ⟨a₁,h₁,h⟩ := Res.bind_inversion h
    obtain ⟨a₂,h₂,h⟩ := Res.bind_inversion h
    cases h
    simp only [List.mem_append,large_arg_nolabel h₁,large_arg_nolabel h₂,false_or] at m
    apply Classical.byContradiction
    intro ne
    exact of_nolabel nolabel_loadimm (by simp [ne]) m

private theorem inline_label {ef : ExternalFunction} {args : List Arg} {res : Result}
    (h : Inline.inline cfg lbl ef args res = .ok a) (m : .Plabel l ∈ a) : l = lbl := by
  unfold Inline.inline at h
  split at h
  · cases h; simp at m
  · cases h; simp at m
  · cases h; simp at m
  · split at h
    · split at h <;> try contradiction
      next ha => cases h; exact (arith_nolabel ha m).elim
    · obtain ⟨_,_,h⟩ := Res.bind_inversion h
      cases h; simpa using m
  · obtain ⟨⟨p,_,_⟩,hp,h⟩ := Res.bind_inversion h
    cases h; simp [address_nolabel hp] at m
  · obtain ⟨⟨p,_,_⟩,hp,h⟩ := Res.bind_inversion h
    cases h; simp [address_nolabel hp] at m
  · exact memcpy_label h m
  · dsimp only at h
    split at h <;> cases h <;> revert m <;> split <;> simp
  · cases h

private theorem lower_label (h : lower cfg sg lbl i = .ok a) (m : .Plabel l ∈ a) :
    i = .Plabel l ∨ l = lbl := by
  have single : Res.ok [i] = Res.ok a → i = .Plabel l := by
    intro e; cases e; simpa using (List.mem_singleton.mp m).symm
  have c := @copies_nolabel l
  cases i <;> try exact .inl (single h)
  case Pallocframe => exact (allocate_nolabel h m).elim
  case Pfreeframe => exact (release_nolabel h m).elim
  case Pbuiltin ef args res => exact .inr (inline_label h m)
  case Pbsymb => cases h; simp [fixup_arguments,c] at m
  case Pbreg r s => cases h; revert m; split <;> simp [fixup_arguments,fixup_result,c]
  case Pblreg => cases h; simp [fixup_arguments,fixup_result,c] at m
  case Pblsymb => cases h; simp [fixup_arguments,fixup_result,c] at m

private theorem code_label (h : lower_code cfg sg x lbl = .ok a) (m : .Plabel l ∈ a) :
    .Plabel l ∈ x ∨ (lbl.toNat ≤ l.toNat ∧ l.toNat < lbl.toNat + 2*x.length) := by
  induction x generalizing a lbl with
  | nil => cases h; cases m
  | cons i x ih =>
    obtain ⟨p,hp,h⟩ := Res.bind_inversion h
    obtain ⟨q,hq,h⟩ := Res.bind_inversion h
    cases h
    rcases List.mem_append.mp m with m|m
    · rcases lower_label hp m with rfl|rfl
      · simp
      · exact .inr ⟨Nat.le_refl _,by simp⟩
    · rcases ih hq m with h|⟨a,b⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [Pos.toNat_succ,Pos.toNat_succ] at a b
        exact .inr ⟨by omega,by simp; omega⟩

theorem Layout.label {f xf : Function} {n : Nat} (L : Layout cfg f xf)
    (h : label_pos l 0 f.fn_code = some n) :
    label_pos l 0 xf.fn_code = some (place cfg f n) ∧ n ≤ f.fn_code.length := by
  obtain ⟨x,y,e,rfl,no⟩ := label_inv h
  have below := fresh_above f.fn_code (.Plabel l) (by rw [e]; simp)
  simp only [labelBound] at below
  obtain ⟨a,b,ha,hb,hc⟩ := L.split e
  have d : f.fn_code.drop x.length = .Plabel l :: y := by rw [e,List.drop_left]
  obtain ⟨p,hp,_,next⟩ := L.head d
  cases hp
  obtain ⟨q,hq,hb⟩ := Res.bind_inversion hb
  cases hb
  have pl : place cfg f x.length = (fixup_arguments cfg .incoming f.fn_sig ++ a).length := by
    have t : f.fn_code.take x.length = x := by rw [e,List.take_left]
    simp only [place,t,ha,List.length_append]
  constructor
  · rw [hc,show [Instruction.Plabel l] ++ q = .Plabel l :: q from rfl,label_found,
      show 0 + x.length + 1 = x.length + 1 by omega,next,pl]
    · rw [Nat.zero_add]; rfl
    · intro m
      rcases List.mem_append.mp m with m|m
      · exact copies_nolabel m
      · rcases code_label ha m with m|m
        · exact no m
        · omega
  · rw [e]; simp

/-- The label of the loop that the instruction at `n` expands to. -/
theorem Layout.own_label {f xf : Function} {n : Nat} {u v : Code} (L : Layout cfg f xf)
    (h : f.fn_code.drop n = i :: k)
    (e : lower cfg f.fn_sig (label_at f n) i = .ok (u ++ .Plabel (label_at f n) :: v))
    (no : .Plabel (label_at f n) ∉ u) :
    label_pos (label_at f n) 0 xf.fn_code = some (place cfg f n + u.length + 1) := by
  have lt : n < f.fn_code.length := by
    have := congrArg List.length h
    simp at this; omega
  have num : (label_at f n).toNat = (fresh f.fn_code).toNat + 2*n := later_toNat
  obtain ⟨a,b,ha,hb,hc⟩ := L.split (x := f.fn_code.take n) (y := i :: k) (by rw [← h,List.take_append_drop])
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at hb
  obtain ⟨p,hp,hb⟩ := Res.bind_inversion hb
  obtain ⟨q,hq,hb⟩ := Res.bind_inversion hb
  cases hb
  rw [e] at hp; cases hp
  have pl : place cfg f n = (fixup_arguments cfg .incoming f.fn_sig ++ a).length := by simp [place,ha]
  rw [hc,show fixup_arguments cfg .incoming f.fn_sig ++ a ++ (u ++ .Plabel (label_at f n) :: v ++ q) =
    (fixup_arguments cfg .incoming f.fn_sig ++ a ++ u) ++ .Plabel (label_at f n) :: (v ++ q) by simp,label_found,pl]
  · simp; omega
  · intro m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · exact copies_nolabel m
      · rcases code_label ha m with m|m
        · have := fresh_above f.fn_code _ (List.mem_of_mem_take m)
          simp only [labelBound] at this
          omega
        · rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at m
          omega
    · exact no m

end LCC.ARM.Expanded
