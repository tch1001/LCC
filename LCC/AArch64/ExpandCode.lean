/-
  The shape of expanded functions: a list of groups, one for each source
  instruction, whose labels do not clash. Positions and label lookup in the
  expanded code follow from positions in the source.
-/
import LCC.AArch64.Expand
import LCC.AArch64.ExpandShape

namespace LCC.AArch64.Expand
open Asm

/-- What may stand in for `i`, when `l` is the label reserved for it. -/
inductive Expansion (e : Env) (l : Label) (i : Instruction) : Code → Prop where
  | direct {rest c} (h : expandInstr e l i rest = .ok c) : Expansion e l i c
  | long {target range c} (h : relaxed l i = some (target, range, c)) : Expansion e l i c

inductive Groups (e : Env) : Label → List Group → Prop where
  | nil {l} : Groups e l []
  | cons {l i c gs} (h : Expansion e l i c) (tail : Groups e l.succ gs) : Groups e l ((i, c) :: gs)

theorem expandGroups_shape {e : Env} {l : Label} {c : Code} {gs : List Group}
    (h : expandGroups e l c = .ok gs) : Groups e l gs ∧ gs.map Prod.fst = c := by
  induction c generalizing l gs with
  | nil =>
    cases h
    exact ⟨.nil, rfl⟩
  | cons i c ih =>
    simp only [expandGroups, Res.bind_def, Res.pure_def] at h
    cases hi : expandInstr e l i c <;> simp only [hi, Res.bind] at h <;> try contradiction
    cases ht : expandGroups e l.succ c <;> simp only [ht] at h <;> try contradiction
    cases h
    obtain ⟨tail, eq⟩ := ih ht
    exact ⟨.cons (.direct hi) tail, by simp [eq]⟩

theorem relaxPass_shape {e : Env} {tbl : PTree.t Int} {l : Label} {pc : Int} {gs : List Group}
    (h : Groups e l gs) : Groups e l (relaxPass tbl l pc gs).2 ∧
      (relaxPass tbl l pc gs).2.map Prod.fst = gs.map Prod.fst := by
  induction h generalizing pc with
  | nil => exact ⟨.nil, rfl⟩
  | @cons l i c gs h _ ih =>
    have ih := @ih (pc + codeSize c)
    simp only [relaxPass]
    split
    · rename_i heq
      split
      · exact ⟨.cons (.long heq) ih.1, by simp [ih.2]⟩
      · exact ⟨.cons h ih.1, by simp [ih.2]⟩
    · exact ⟨.cons h ih.1, by simp [ih.2]⟩

theorem relax_shape {e : Env} {l : Label} {fuel : Nat} {gs gs' : List Group}
    (h : Groups e l gs) (r : relax l fuel gs = .ok gs') :
    Groups e l gs' ∧ gs'.map Prod.fst = gs.map Prod.fst := by
  induction fuel generalizing gs with
  | zero => contradiction
  | succ n ih =>
    unfold relax at r
    have pass := relaxPass_shape (tbl := labelMap (PTree.empty Int) 0 gs) (pc := 0) h
    split at r
    · cases r
      exact ⟨h, rfl⟩
    · rename_i hp
      rw [hp] at pass
      obtain ⟨shape, eq⟩ := ih pass.1 r
      exact ⟨shape, eq.trans pass.2⟩

theorem groups_shape {abi : Archi.AbiKind} {f : Asm.Function} {gs : List Group}
    (h : groups abi f = .ok gs) :
    Groups (envOf abi f) (fresh f.fn_code) gs ∧ gs.map Prod.fst = f.fn_code := by
  simp only [groups, Res.bind_def] at h
  cases hg : expandGroups (envOf abi f) (fresh f.fn_code) f.fn_code <;>
    simp only [hg, Res.bind] at h <;> try contradiction
  obtain ⟨shape, eq⟩ := expandGroups_shape hg
  obtain ⟨shape', eq'⟩ := relax_shape shape h
  exact ⟨shape', eq'.trans eq⟩

theorem expand_function_inv {abi : Archi.AbiKind} {f tf : Asm.Function}
    (h : expand_function abi f = .ok tf) :
    ∃ gs, groups abi f = .ok gs ∧ tf.fn_code = flatten gs ∧ tf.fn_sig = f.fn_sig ∧
      list_length_z tf.fn_code ≤ POfs.max_unsigned ∧ (bytes tf.fn_code : Int) ≤ POfs.max_unsigned := by
  simp only [expand_function, Res.bind_def, Res.pure_def] at h
  cases hg : groups abi f <;> simp only [hg, Res.bind] at h <;> try contradiction
  split at h
  · contradiction
  · cases h
    exact ⟨_, rfl, rfl, rfl, Int.max_le.mp (Int.le_of_not_gt (by assumption))⟩

/-! ## Splitting -/

theorem flatten_append (a b : List Group) : flatten (a ++ b) = flatten a ++ flatten b := by
  simp [flatten]

theorem flatten_cons (i : Instruction) (c : Code) (b : List Group) :
    flatten ((i, c) :: b) = c ++ flatten b := rfl

/-- The label reserved for the instruction `n` places later. -/
def later (l : Label) : Nat → Label
  | 0 => l
  | n + 1 => later l.succ n

theorem later_toNat (l : Label) (n : Nat) : (later l n).toNat = l.toNat + n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [later, ih, Pos.toNat_succ]; omega

theorem Groups.split {e : Env} {l : Label} {a b : List Group} (h : Groups e l (a ++ b)) :
    Groups e l a ∧ Groups e (later l a.length) b := by
  induction a generalizing l with
  | nil => exact ⟨.nil, h⟩
  | cons g a ih =>
    cases h with
    | cons hd tl =>
      obtain ⟨p, q⟩ := ih tl
      exact ⟨.cons hd p, q⟩

theorem divide {gs : List Group} {a b : Code}
    (h : gs.map Prod.fst = a ++ b) : ∃ x y, gs = x ++ y ∧ x.map Prod.fst = a ∧ y.map Prod.fst = b := by
  obtain ⟨x, y, rfl, hx, hy⟩ := List.map_eq_append_iff.mp h
  exact ⟨x, y, rfl, hx, hy⟩

/-! ## Labels -/

theorem label_pos_skip {lbl : Label} {a : Code} (h : ∀ x ∈ a, x ≠ .Plabel lbl) (b : Code) (pos : Int) :
    label_pos lbl pos (a ++ b) = label_pos lbl (pos + list_length_z a) b := by
  induction a generalizing pos with
  | nil => simp [list_length_z]
  | cons i a ih =>
    rw [List.cons_append, label_pos, if_neg (fun e => h i (by simp) ((is_label_correct _ _).mp e)),
      ih (fun x hx => h x (by simp [hx]))]
    congr 1
    simp only [list_length_z, List.length_cons]
    omega

theorem label_pos_here (lbl : Label) (c : Code) (pos : Int) :
    label_pos lbl pos (.Plabel lbl :: c) = some (pos + 1) := by
  rw [label_pos, if_pos ((is_label_correct _ _).mpr rfl)]

theorem label_pos_split {lbl : Label} {c : Code} {pos p : Int} (h : label_pos lbl pos c = some p) :
    ∃ a b, c = a ++ .Plabel lbl :: b ∧ (∀ x ∈ a, x ≠ .Plabel lbl) ∧ p = pos + list_length_z a + 1 := by
  induction c generalizing pos with
  | nil => contradiction
  | cons i c ih =>
    rw [label_pos] at h
    split at h
    · rename_i hi
      cases (is_label_correct _ _).mp hi
      cases h
      exact ⟨[], c, rfl, by simp, by simp [list_length_z]⟩
    · rename_i hi
      obtain ⟨a, b, rfl, none, rfl⟩ := ih h
      refine ⟨i :: a, b, rfl, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact fun e => hi ((is_label_correct _ _).mpr e)
        · exact none x hx
      · simp only [list_length_z, List.length_cons]
        omega

/-- No label is defined in `c`. -/
def NoLabel (c : Code) : Prop := ∀ x, .Plabel x ∉ c

theorem NoLabel.plain {c : Code} (h : ∀ i ∈ c, plain i = true) : NoLabel c :=
  fun x hx => by cases h _ hx

theorem NoLabel.append {a b : Code} (ha : NoLabel a) (hb : NoLabel b) : NoLabel (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem fresh_above (c : Code) {x : Label} (h : .Plabel x ∈ c) : x.toNat < (fresh c).toNat := by
  let step := fun (next : Label) (i : Instruction) => match i with
    | .Plabel l => if l.toNat < next.toNat then next else l.succ
    | _ => next
  have grows : ∀ (c : Code) (n : Label), n.toNat ≤ (c.foldl step n).toNat := by
    intro c
    induction c with
    | nil => exact fun _ => Nat.le_refl _
    | cons i c ih =>
      intro n
      refine Nat.le_trans ?_ (ih (step n i))
      cases i <;> try exact Nat.le_refl _
      simp only [step]
      split
      · exact Nat.le_refl _
      · rw [Pos.toNat_succ]
        omega
  have bound : ∀ (c : Code) (n : Label), .Plabel x ∈ c → x.toNat < (c.foldl step n).toNat := by
    intro c
    induction c with
    | nil => simp
    | cons i c ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | h
      · refine Nat.lt_of_lt_of_le ?_ (grows c (step n (.Plabel x)))
        simp only [step]
        split
        · assumption
        · rw [Pos.toNat_succ]
          omega
      · exact ih _ h
  exact bound c .xH h

theorem NoLabel.addimm64 (rd r1 : Iregsp) (n : Int64) : NoLabel (Asmgen.addimm64 rd r1 n []) := by
  have aux : ∀ (ins : Iregsp → Iregsp → Int → Instruction) (n : Int),
      (∀ a b c x, ins a b c ≠ .Plabel x) → NoLabel (Asmgen.addimm_aux ins rd r1 n []) := by
    intro ins n h x hx
    simp only [Asmgen.addimm_aux] at hx
    split at hx
    · simp only [List.mem_singleton] at hx
      exact h _ _ _ _ hx.symm
    · split at hx
      · simp only [List.mem_singleton] at hx
        exact h _ _ _ _ hx.symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        exact hx.elim (fun e => h _ _ _ _ e.symm) (fun e => h _ _ _ _ e.symm)
  unfold Asmgen.addimm64
  dsimp only
  split
  · exact aux _ _ (by simp)
  · split
    · exact aux _ _ (by simp)
    · split
      · obtain ⟨p, hp, e⟩ := prefix_loadimm64 .X16 (I64.neg n)
        rw [e]
        exact (NoLabel.plain hp).append (by intro x hx; simp at hx)
      · obtain ⟨p, hp, e⟩ := prefix_loadimm64 .X16 n
        rw [e]
        exact (NoLabel.plain hp).append (by intro x hx; simp at hx)

theorem NoLabel.loadimm32 (rd : Ireg) (n : Int32) : NoLabel (Asmgen.loadimm32 rd n []) := by
  obtain ⟨p, hp, e⟩ := prefix_loadimm32 rd n
  rw [e]
  exact (NoLabel.plain hp).append (by intro x hx; simp at hx)

theorem NoLabel.cons {i : Instruction} {c : Code} (h : ∀ x, i ≠ .Plabel x) (t : NoLabel c) :
    NoLabel (i :: c) :=
  fun x hx => (List.mem_cons.mp hx).elim (fun e => h x e.symm) (t x)

theorem NoLabel.nil : NoLabel [] := fun _ h => by cases h

/-- Continue an `addimm64` with other code. -/
theorem addimm64_append (rd r1 : Iregsp) (n : Int64) (k : Code) :
    Asmgen.addimm64 rd r1 n k = Asmgen.addimm64 rd r1 n [] ++ k := by
  have aux : ∀ (ins : Iregsp → Iregsp → Int → Instruction) (n : Int),
      Asmgen.addimm_aux ins rd r1 n k = Asmgen.addimm_aux ins rd r1 n [] ++ k := by
    intro ins n
    unfold Asmgen.addimm_aux
    dsimp only
    split
    · rfl
    · split <;> rfl
  unfold Asmgen.addimm64
  dsimp only
  split
  · exact aux _ _
  · split
    · exact aux _ _
    · split
      · obtain ⟨p, _, e⟩ := prefix_loadimm64 .X16 (I64.neg n)
        rw [e, e]
        simp
      · obtain ⟨p, _, e⟩ := prefix_loadimm64 .X16 n
        rw [e, e]
        simp

macro "no_label" : tactic => `(tactic|
  repeat first
    | exact NoLabel.nil
    | exact NoLabel.addimm64 _ _ _
    | exact NoLabel.loadimm32 _ _
    | exact NoLabel.plain (by assumption)
    | refine NoLabel.append ?_ ?_
    | refine NoLabel.cons (by intro x hx; cases hx) ?_
    | split
    | (rw [addimm64_append]))

theorem NoLabel.allocate (sz : Int) (link : Ptrofs) : NoLabel (allocate sz link) := by
  unfold Expand.allocate moveSP
  dsimp only
  no_label

theorem NoLabel.saveRegisters (ir fr : Nat) : NoLabel (saveRegisters ir fr) := by
  refine .cons (by intro x hx; cases hx) (.append ?_ ?_)
  · unfold saveInts
    split <;> no_label
  · intro x hx
    obtain ⟨p, _, e⟩ := List.mem_map.mp hx
    cases e

theorem NoLabel.prologue (e : Env) (sz : Int) (link : Ptrofs) : NoLabel (prologue e sz link) := by
  unfold Expand.prologue
  split
  · dsimp only
    refine .cons (by intro x hx; cases hx) (.append (.saveRegisters _ _) ?_)
    exact fun x hx => NoLabel.allocate sz link x (List.mem_of_mem_tail hx)
  · exact .allocate _ _

theorem NoLabel.va_start {e : Env} {r : Ireg} {c : Code} (h : va_start e r = .ok c) : NoLabel c := by
  unfold Expand.va_start at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      split
      · unfold va_start_aapcs64
        dsimp only
        no_label
      · unfold va_start_apple
        dsimp only
        no_label

theorem NoLabel.volatileAccess {chunk : MemoryChunk} {arg : BuiltinArg Preg}
    {access : Iregsp → Ptrofs → Res Instruction} {c : Code}
    (ha : ∀ b o i, access b o = .ok i → ∀ x, i ≠ .Plabel x)
    (h : volatileAccess chunk arg access = .ok c) : NoLabel c := by
  have offset : ∀ base ofs, (if Asmgen.offset_representable (size_chunk chunk) (POfs.to_int64 ofs) then do
      return [← access base ofs]
    else do
      return Asmgen.addimm64 (.RR1 .X16) base (POfs.to_int64 ofs) [← access (.RR1 .X16) POfs.zero]) =
        Res.ok c → NoLabel c := by
    intro base ofs h
    simp only [Res.bind_def, Res.pure_def] at h
    split at h
    · cases hi : access base ofs <;> simp only [hi, Res.bind] at h <;> try contradiction
      cases h
      exact .cons (ha _ _ _ hi) .nil
    · cases hi : access (.RR1 .X16) POfs.zero <;> simp only [hi, Res.bind] at h <;> try contradiction
      cases h
      rw [addimm64_append]
      exact .append (.addimm64 _ _ _) (.cons (ha _ _ _ hi) .nil)
  unfold Expand.volatileAccess at h
  dsimp only at h
  split at h
  · simp only [Res.bind_def, Res.pure_def] at h
    rename_i r
    cases hi : access (.RR1 r) POfs.zero <;> simp only [hi, Res.bind] at h <;> try contradiction
    cases h
    exact .cons (ha _ _ _ hi) .nil
  · exact offset _ _ h
  · exact offset _ _ h
  · contradiction

theorem NoLabel.vload {chunk : MemoryChunk} {base : Iregsp} {ofs : Ptrofs} {res : BuiltinRes Preg}
    {i : Instruction} (h : vloadAt chunk base ofs res = .ok i) (x : Label) : i ≠ .Plabel x := by
  unfold vloadAt at h
  dsimp only at h
  split at h <;> cases h <;> intro hx <;> cases hx

theorem NoLabel.vstore {chunk : MemoryChunk} {base : Iregsp} {ofs : Ptrofs} {src : BuiltinArg Preg}
    {i : Instruction} (h : vstoreAt chunk base ofs src = .ok i) (x : Label) : i ≠ .Plabel x := by
  unfold vstoreAt at h
  dsimp only at h
  split at h <;> cases h <;> intro hx <;> cases hx

theorem NoLabel.annotVal {kind : Pos} {txt : String} {targ : Typ} {args : List (BuiltinArg Preg)}
    {res : BuiltinRes Preg} {c : Code} (h : annotVal kind txt targ args res = .ok c) : NoLabel c := by
  unfold Expand.annotVal at h
  dsimp only at h
  split at h <;> cases h <;> no_label

theorem NoLabel.copySmall (n : Nat) (rs : Iregsp) (os : Ptrofs) (rd : Iregsp) (od : Ptrofs) (sz : Int) :
    NoLabel (copySmall n rs os rd od sz) := by
  induction n generalizing os od sz with
  | zero => exact .nil
  | succ n ih =>
    unfold Expand.copySmall
    dsimp only
    repeat (first
      | exact .nil
      | refine .append (by no_label) (ih _ _ _)
      | split)

theorem NoLabel.memcpySmall {sz : Int} {src dst : BuiltinArg Preg} {c : Code}
    (h : memcpySmall sz src dst = .ok c) : NoLabel c := by
  have arg : ∀ {a tmp r}, memcpy_small_arg sz a tmp = .ok r → NoLabel r.1 := by
    intro a tmp r h
    unfold memcpy_small_arg at h
    split at h
    · cases h; exact .nil
    · split at h
      · cases h; exact .nil
      · cases h; exact .addimm64 _ _ _
    · contradiction
  simp only [Expand.memcpySmall, Res.bind_def, Res.pure_def] at h
  generalize hs : memcpy_small_arg sz src _ = a at h
  cases a <;> simp only [Res.bind] at h <;> try contradiction
  generalize hd : memcpy_small_arg sz dst _ = b at h
  cases b <;> simp only at h <;> try contradiction
  cases h
  exact .append (.append (arg hs) (arg hd)) (.copySmall _ _ _ _ _ _)

theorem labels_memcpyBig {sz : Int} {src dst : BuiltinArg Preg} {l x : Label} {c : Code}
    (h : memcpyBig sz src dst l = .ok c) (hx : .Plabel x ∈ c) : x = l := by
  have arg : ∀ {a tmp c}, memcpy_big_arg a tmp = .ok c → NoLabel c := by
    intro a tmp c h
    unfold memcpy_big_arg at h
    split at h <;> cases h
    · no_label
    · exact .addimm64 _ _ _
  simp only [Expand.memcpyBig, Res.bind_def, Res.pure_def] at h
  generalize hs : memcpy_big_arg src _ = a at h
  cases a <;> simp only [Res.bind] at h <;> try contradiction
  generalize hd : memcpy_big_arg dst _ = b at h
  cases b <;> simp only at h <;> try contradiction
  cases h
  have tail : NoLabel (copyTail sz) := by
    unfold copyTail
    no_label
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact absurd hx (arg hs x)
  · exact absurd hx (arg hd x)
  · exact absurd hx (NoLabel.loadimm32 _ _ x)
  · simpa [copyLoop] using hx
  · exact absurd hx (tail x)

theorem NoLabel.expandInline {e : Env} {name : String} {args : List (BuiltinArg Preg)}
    {res : BuiltinRes Preg} {c : Code} (h : expandInline e name args res = .ok c) : NoLabel c := by
  have find : ∀ {table : List (String × Code)}, (∀ p ∈ table, ∀ x, .Plabel x ∉ p.2) →
      (match table.lookup name with
        | some c => Res.ok c
        | none => .error (msg ("unrecognized builtin " ++ name))) = .ok c → NoLabel c := by
    intro table all h
    split at h
    · rename_i hc
      cases h
      obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hc
      exact all (name, c) (by simp)
    · contradiction
  have ints : ∀ r a, ∀ p ∈ inlineInt r a, ∀ x, Instruction.Plabel x ∉ p.2 := by
    intro r a p hp x
    simp only [inlineInt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  have floats : ∀ r a, ∀ p ∈ inlineFloat r a, ∀ x, Instruction.Plabel x ∉ p.2 := by
    intro r a p hp x
    simp only [inlineFloat, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  unfold Expand.expandInline at h
  dsimp only at h
  split at h
  · refine find ?_ h
    simp [inlineNone]
  · split at h
    · exact .va_start h
    · split at h
      · exact find (ints _ _) h
      · contradiction
  · split at h
    · exact find (floats _ _) h
    · contradiction
  · contradiction

theorem NoLabel.extraBody {b : ExtraBuiltin} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} {c : Code}
    (h : extraBody b args res = .ok c) : NoLabel c := by
  unfold Expand.extraBody at h
  dsimp only at h
  split at h <;> cases h <;> simp [NoLabel]

theorem labels_body {l x : Label} {ef : ExternalFunction} {args : List (BuiltinArg Preg)}
    {res : BuiltinRes Preg} {c : Code} (h : builtinBody l ef args res = .ok c)
    (hx : .Plabel x ∈ c) : x = l := by
  have no : NoLabel c → x = l := fun h => absurd hx (h x)
  unfold builtinBody at h
  split at h
  · split at h
    · exact no (.volatileAccess (fun _ _ _ h => NoLabel.vload h) h)
    · contradiction
  · split at h
    · exact no (.volatileAccess (fun _ _ _ h => NoLabel.vstore h) h)
    · contradiction
  · split at h
    · split at h
      · exact no (.memcpySmall h)
      · exact labels_memcpyBig h hx
    · contradiction
  · split at h
    · exact no (.extraBody h)
    · cases h
      simp at hx
  · cases h
    simp at hx

theorem expandBuiltin_kept {b : Res Code} {i : Instruction} {c : Code}
    (h : (b.bind fun body => .ok (i :: body)) = .ok c) : ∃ body, b = .ok body ∧ i :: body = c := by
  cases b with
  | ok body => exact ⟨body, rfl, Res.ok.inj h⟩
  | error e => cases h

theorem labels_builtin {e : Env} {l x : Label} {ef : ExternalFunction} {args : List (BuiltinArg Preg)}
    {res : BuiltinRes Preg} {c : Code} (h : expandBuiltin e l ef args res = .ok c)
    (hx : .Plabel x ∈ c) : x = l := by
  have no : NoLabel c → x = l := fun h => absurd hx (h x)
  unfold expandBuiltin at h
  split at h
  · split at h
    · obtain ⟨body, hb, h⟩ := expandBuiltin_kept h
      cases h
      simp only [List.mem_cons, reduceCtorEq, false_or] at hx
      exact labels_body hb hx
    · exact no (.expandInline h)
  · exact no (.annotVal h)
  all_goals first
    | contradiction
    | skip
  all_goals
    obtain ⟨body, hb, h⟩ := expandBuiltin_kept h
    cases h
    simp only [List.mem_cons, reduceCtorEq, false_or] at hx
    exact labels_body hb hx

/-- The only labels in the replacement of `i` are the label that `i` itself
    defines and the one reserved for it. -/
theorem Expansion.labels {e : Env} {l x : Label} {i : Instruction} {c : Code}
    (h : Expansion e l i c) (hx : .Plabel x ∈ c) : i = .Plabel x ∨ x = l := by
  cases h with
  | direct h =>
    unfold expandInstr at h
    split at h
    · split at h
      · cases h
        exact absurd hx (NoLabel.prologue _ _ _ x)
      · contradiction
    · cases h
      exact absurd hx (NoLabel.addimm64 _ _ _ x)
    · cases h
      refine absurd hx ?_
      split <;> simp
    · exact .inr (labels_builtin h hx)
    · cases h
      simp only [List.mem_singleton] at hx
      exact .inl hx.symm
  | long h =>
    cases i <;> simp only [relaxed] at h <;> try contradiction
    all_goals
      cases h
      simp at hx
      exact .inr hx

end LCC.AArch64.Expand
