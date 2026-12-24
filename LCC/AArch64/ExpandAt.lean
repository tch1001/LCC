/-
  Positions in expanded code that correspond to positions in the source, and
  the execution of straight-line fragments, single instructions, jumps and
  conditional branches from such positions.
-/
import LCC.AArch64.ExpandCode
import LCC.AArch64.ExpandFlags

namespace LCC.AArch64.Expand
open Asm Smallstep

/-- The program counter is at the replacement of the suffix `c` of `tf`. -/
def At (abi : Archi.AbiKind) (ge : Genv) (tf : Function) (b : Block) (rs : Regset) (c : Code) : Prop :=
  ∃ xf pre suf, LCC.Genv.find_funct_ptr ge b = some (.Internal xf) ∧
    expand_function abi tf = .ok xf ∧ groups abi tf = .ok (pre ++ suf) ∧
    suf.map Prod.fst = c ∧ rs .PC = .Vptr b (POfs.repr (list_length_z (flatten pre)))

/-- Instructions that are replaced by themselves. -/
def single : Instruction → Bool
  | .Pallocframe _ _ _ | .Pfreeframe _ _ | .Pbuiltin _ _ _ | .Pbc _ _ | .Pcbnz _ _ _ | .Pcbz _ _ _
  | .Ptbnz _ _ _ _ | .Ptbz _ _ _ _ => false
  | _ => true

theorem single_plain {i : Instruction} (p : plain i = true) : single i = true := by
  cases i <;> first | rfl | cases p

theorem Expansion.single {e : Env} {l : Label} {i : Instruction} {c : Code} (h : Expansion e l i c)
    (s : single i = true) : c = [i] := by
  cases h with
  | direct h => cases i <;> first | (cases s; done) | (cases h; rfl)
  | long h => cases i <;> first | (cases s; done) | (cases h; done)

theorem Groups.single {e : Env} {l : Label} {gs : List Group} (h : Groups e l gs)
    (s : ∀ i ∈ gs.map Prod.fst, single i = true) : flatten gs = gs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    rw [flatten_cons, hd.single (s _ (by simp)), ih (fun i hi => s i (List.mem_cons_of_mem _ hi))]
    rfl

/-- The labels in the code of consecutive groups. -/
theorem Groups.labels {e : Env} {l x : Label} {gs : List Group} (h : Groups e l gs)
    (hx : .Plabel x ∈ flatten gs) :
    .Plabel x ∈ gs.map Prod.fst ∨ ∃ n, n < gs.length ∧ x = later l n := by
  induction h with
  | nil => cases hx
  | cons hd _ ih =>
    rw [flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases hd.labels hx with rfl | rfl
      · exact .inl (by simp)
      · exact .inr ⟨0, by simp, rfl⟩
    · rcases ih hx with h | ⟨n, hn, rfl⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨n + 1, by simpa using hn, rfl⟩

theorem At.expose {abi ge tf b rs p k} (h : At abi ge tf b rs (p ++ k)) :
    ∃ xf pre mid suf, LCC.Genv.find_funct_ptr ge b = some (.Internal xf) ∧
      groups abi tf = .ok (pre ++ (mid ++ suf)) ∧ xf.fn_code = flatten pre ++ (flatten mid ++ flatten suf) ∧
      list_length_z xf.fn_code ≤ POfs.max_unsigned ∧
      mid.map Prod.fst = p ∧ suf.map Prod.fst = k ∧
      rs .PC = .Vptr b (POfs.repr (list_length_z (flatten pre))) ∧
      Located ge rs (flatten mid ++ flatten suf) ∧
      ∀ t, t .PC = .Vptr b (POfs.repr (list_length_z (flatten pre ++ flatten mid))) → At abi ge tf b t k := by
  obtain ⟨xf, pre, suf, fn, ex, gr, map, pc⟩ := h
  obtain ⟨mid, suf, rfl, hm, hs⟩ := divide map
  obtain ⟨gs, gr', code, _, bound, _⟩ := expand_function_inv ex
  cases gr.symm.trans gr'
  have code' : xf.fn_code = flatten pre ++ (flatten mid ++ flatten suf) := by
    rw [code, flatten_append, flatten_append]
  refine ⟨xf, pre, mid, suf, fn, gr, code', bound, hm, hs, pc, ⟨b, xf, _, fn, bound, code', pc⟩, ?_⟩
  intro t ht
  exact ⟨xf, pre ++ mid, suf, fn, ex, by rw [gr, List.append_assoc], hs, by rw [ht, flatten_append]⟩

/-- Recover a source position from a position after some replacement. -/
theorem located_after {ge : Genv} {b : Block} {xf : Function} {p c : Code} {t : Regset}
    (fn : LCC.Genv.find_funct_ptr ge b = some (.Internal xf)) (code : xf.fn_code = p ++ c)
    (loc : Located ge t c) (pc : InBlock t b) :
    t .PC = .Vptr b (POfs.repr (list_length_z p)) := by
  obtain ⟨b', f', pre', fn', _, code', pc'⟩ := loc
  obtain ⟨ofs, h⟩ := pc
  cases (Val.Vptr.inj (h.symm.trans pc')).1
  cases fn.symm.trans fn'
  rw [pc', List.append_cancel_right (code.symm.trans code')]

theorem At.block {abi ge tf b rs c} (h : At abi ge tf b rs c) : InBlock rs b := by
  obtain ⟨_, _, _, _, _, _, _, pc⟩ := h
  exact ⟨_, pc⟩

/-- A theorem about unexpanded executions of `c` also holds for expanded
    code. The registers and memory reached are the same. -/
theorem At.replay [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Function}
    {b : Block} {c k : Code} {rs : Regset} {m : Mem} {Q : Regset → Mem → Prop}
    (loc : At abi ge tf b rs (c ++ k)) (p : ∀ i ∈ c, plain i = true)
    (al : Expanded.Aligned (rs .SP)) (fl : Flags rs)
    (thm : ∀ (rel' : Relocation) (ge' : Genv),
      (∀ id, LCC.Genv.find_symbol ge' id = LCC.Genv.find_symbol ge id) → Ends abi rel' ge' rs c →
      Located ge' rs c → ∃ t m', Star (Asm.Step abi rel') ge' (.State rs m) E0 (.State t m') ∧
        Located ge' t [] ∧ SameBlock rs t ∧ Q t m') :
    ∃ t m', Star (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧
      (c ≠ [] → Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m')) ∧
      At abi ge tf b t k ∧ t .SP = rs .SP ∧ Flags t ∧ Bounded m m' ∧ Q t m' := by
  obtain ⟨xf, pre, mid, suf, fn, gr, code, _, hm, hs, pc, here, next⟩ := loc.expose
  have gm : flatten mid = c := by
    have shape := (groups_shape gr).1.split.2.split.1
    rw [shape.single (fun i hi => single_plain (p i (hm ▸ hi))), hm]
  rw [gm] at here
  obtain ⟨t, m', run, q⟩ := isolate abi p here thm
  obtain ⟨star, plus, after, sp, block⟩ := run.steps abi p here al
  refine ⟨t, m', star, plus, next t ?_, sp, run.flags p fl, run.bounded p, q⟩
  exact located_after fn (by rw [code, List.append_assoc]) after (block b ⟨_, pc⟩)

/-- The same for executions of at least one step. -/
theorem At.replay_plus [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv}
    {tf : Function} {b : Block} {c k : Code} {rs : Regset} {m : Mem} {Q : Regset → Mem → Prop}
    (loc : At abi ge tf b rs (c ++ k)) (p : ∀ i ∈ c, plain i = true)
    (al : Expanded.Aligned (rs .SP)) (fl : Flags rs)
    (thm : ∀ (rel' : Relocation) (ge' : Genv),
      (∀ id, LCC.Genv.find_symbol ge' id = LCC.Genv.find_symbol ge id) → Located ge' rs c →
      ∃ t m', Plus (Asm.Step abi rel') ge' (.State rs m) E0 (.State t m') ∧
        Located ge' t [] ∧ SameBlock rs t ∧ Q t m') :
    ∃ t m', Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m') ∧
      At abi ge tf b t k ∧ t .SP = rs .SP ∧ Flags t ∧ Bounded m m' ∧ Q t m' := by
  obtain ⟨t, m', _, plus, next, sp, fl', less, ne, q⟩ := loc.replay (rel := rel) (m := m)
    (Q := fun t m' => c ≠ [] ∧ Q t m') p al fl (fun rel' ge' sym ends here => by
      obtain ⟨t, m', run, h₁, h₂, q⟩ := thm rel' ge' sym here
      exact ⟨t, m', plus_star _ run, h₁, h₂, ends.nonempty run, q⟩)
  exact ⟨t, m', plus ne, next, sp, fl', less, q⟩

/-- One step from the first instruction of a source position. -/
theorem At.step [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Function}
    {b : Block} {i : Instruction} {k : Code} {rs rs' : Regset} {m m' : Mem}
    (loc : At abi ge tf b rs (i :: k)) (s : single i = true)
    (al : Expanded.usesSP i = true → Expanded.Aligned (rs .SP))
    (run : ∀ f, Expanded.exec rel ge f i rs m = .Next rs' m') :
    Expanded.Step abi rel ge (.State rs m) E0 (.State rs' m') := by
  obtain ⟨xf, pre, mid, suf, fn, gr, code, _, hm, hs, pc, here, next⟩ := At.expose (p := [i]) loc
  have gm : flatten mid = [i] := by
    have shape := (groups_shape gr).1.split.2.split.1
    rw [shape.single (fun j hj => by rw [hm] at hj; cases List.mem_singleton.mp hj; exact s), hm]
  rw [gm] at here
  exact step_at abi here al run

/-- The same for an instruction that depends on the function around it. -/
theorem At.step_in [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Function}
    {b : Block} {i : Instruction} {k : Code} {rs rs' : Regset} {m m' : Mem}
    (loc : At abi ge tf b rs (i :: k)) (s : single i = true) (al : Expanded.usesSP i = false)
    (run : ∀ xf, LCC.Genv.find_funct_ptr ge b = some (.Internal xf) →
      Expanded.exec rel ge xf i rs m = .Next rs' m') :
    Expanded.Step abi rel ge (.State rs m) E0 (.State rs' m') := by
  obtain ⟨xf, pre, mid, suf, fn, gr, code, _, hm, hs, pc, here, next⟩ := At.expose (p := [i]) loc
  have gm : flatten mid = [i] := by
    have shape := (groups_shape gr).1.split.2.split.1
    rw [shape.single (fun j hj => by rw [hm] at hj; cases List.mem_singleton.mp hj; exact s), hm]
  rw [gm] at here
  obtain ⟨b', ofs, f, pc', fn', find⟩ := here.fetch
  cases (Val.Vptr.inj (pc.symm.trans pc')).1
  exact .internal b ofs f i rs m rs' m' pc' fn' find (by simp [al]) (run f fn')

theorem At.next {abi : Archi.AbiKind} {ge : Genv} {tf : Function}
    {b : Block} {i : Instruction} {k : Code} {rs rs' : Regset}
    (loc : At abi ge tf b rs (i :: k)) (s : single i = true)
    (pc' : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) : At abi ge tf b rs' k := by
  obtain ⟨xf, pre, mid, suf, fn, gr, code, _, hm, hs, pc, here, next⟩ := At.expose (p := [i]) loc
  have gm : flatten mid = [i] := by
    have shape := (groups_shape gr).1.split.2.split.1
    rw [shape.single (fun j hj => by rw [hm] at hj; cases List.mem_singleton.mp hj; exact s), hm]
  apply next
  rw [pc', pc, gm]
  exact congrArg _ (position_next _ _)

/-! ## Jumps -/

/-- Labels of earlier instructions, and labels reserved for them, differ from
    a label that `lbl` stands for. -/
theorem goto_position {xf : Function} {b : Block} {ofs : Ptrofs} {lbl : Label} {p c : Code}
    {rs : Regset} (code : xf.fn_code = p ++ .Plabel lbl :: c) (first : ∀ x ∈ p, x ≠ .Plabel lbl)
    (pc : rs .PC = .Vptr b ofs) (m : Mem) :
    goto_label xf lbl rs m =
      .Next (Asm.set rs .PC (.Vptr b (POfs.repr (list_length_z (p ++ [.Plabel lbl]))))) m := by
  unfold goto_label
  rw [code, label_pos_skip first, label_pos_here, pc]
  simp only [Int.zero_add]
  rw [show list_length_z p + 1 = list_length_z (p ++ [.Plabel lbl]) from by simp [list_length_z]]

/-- A label of the source is found at the corresponding place. -/
theorem At.goto {abi : Archi.AbiKind} {ge : Genv} {tf : Function} {b : Block} {c ac pre : Code}
    {lbl : Label} {rs : Regset} (loc : At abi ge tf b rs c) (code : tf.fn_code = pre ++ ac)
    (label : label_pos lbl 0 tf.fn_code = some (list_length_z pre)) :
    ∃ xf ofs, LCC.Genv.find_funct_ptr ge b = some (.Internal xf) ∧
      (∀ temp m, InBlock temp b → goto_label xf lbl temp m =
        .Next (Asm.set temp .PC (.Vptr b ofs)) m) ∧
      ∀ t, t .PC = .Vptr b ofs → At abi ge tf b t ac := by
  obtain ⟨xf, gp, gq, fn, ex, gr, _, _⟩ := loc
  obtain ⟨gs, gr', xcode, _, bound, _⟩ := expand_function_inv ex
  cases gr.symm.trans gr'
  obtain ⟨shape, map⟩ := groups_shape gr
  obtain ⟨a, d, eq, first, pos⟩ := label_pos_split label
  have len : pre = a ++ [.Plabel lbl] ∧ ac = d := by
    have h : pre ++ ac = (a ++ [.Plabel lbl]) ++ d := by rw [← code, eq]; simp
    refine List.append_inj h ?_
    simp only [list_length_z, Int.zero_add] at pos
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨rfl, rfl⟩ := len
  obtain ⟨ga, gb, split, ha, hb⟩ := divide (map.trans eq)
  cases gb with
  | nil => cases hb
  | cons g gb =>
    obtain ⟨i, x⟩ := g
    obtain ⟨rfl, hb'⟩ : i = .Plabel lbl ∧ gb.map Prod.fst = ac := by simpa using hb
    rw [split] at shape xcode gr
    obtain ⟨before, rest⟩ := shape.split
    cases rest with
    | cons here _ =>
      cases here.single rfl
      have low : lbl.toNat < (fresh tf.fn_code).toNat := fresh_above _ (by rw [eq]; simp)
      have none : ∀ j ∈ flatten ga, j ≠ .Plabel lbl := by
        rintro j hj rfl
        rcases before.labels hj with h | ⟨n, _, h⟩
        · rw [ha] at h
          exact first _ h rfl
        · rw [h, later_toNat] at low
          omega
      have full : xf.fn_code = flatten ga ++ .Plabel lbl :: flatten gb := by
        rw [xcode, flatten_append]
        rfl
      refine ⟨xf, POfs.repr (list_length_z (flatten ga ++ [.Plabel lbl])), fn,
        fun temp m h => ?_, fun t ht => ?_⟩
      · obtain ⟨o, h⟩ := h
        exact goto_position full none h m
      · refine ⟨xf, ga ++ [(.Plabel lbl, [.Plabel lbl])], gb, fn, ex, by rw [gr]; simp, hb', ?_⟩
        rw [ht, flatten_append]
        rfl

/-! ## Conditional branches, in either form -/

theorem Expansion.branch {e : Env} {l lbl : Label} {i : Instruction} {c : Code} (h : Expansion e l i c)
    (d : destination i = some lbl) :
    c = [i] ∨ ∃ i', c = [i', .Pb lbl, .Plabel l] ∧ destination i' = some l ∧
      ∀ rs m, Flags rs → taken i' rs m = (taken i rs m).map not := by
  cases h with
  | direct h => left; cases i <;> first | (cases d; done) | (cases h; rfl)
  | long h =>
    obtain ⟨d', i', eq, di, t⟩ := relaxed_shape h
    cases d.symm.trans d'
    exact .inr ⟨i', eq, di, t⟩

private theorem mem_left {a b c : Code} {i : Instruction} (h : i ∈ a) (e : a ++ b = c) : i ∈ c :=
  e ▸ List.mem_append_left _ h

private theorem not_sp {i : Instruction} {lbl : Label} (d : destination i = some lbl) :
    Expanded.usesSP i = false := by
  cases i <;> first | rfl | cases d

private theorem next_other {rs : Regset} {r : Preg} (h : r ≠ .PC) : nextinstr rs r = rs r := if_neg h

/-- A branch leads to the source position that it leads to in the source,
    and changes nothing but the program counter. -/
theorem At.branch [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Function}
    {b : Block} {i : Instruction} {k ac pre : Code} {lbl : Label} {rs : Regset} {m : Mem} {test : Bool}
    (loc : At abi ge tf b rs (i :: k)) (fl : Flags rs) (d : destination i = some lbl)
    (ev : taken i rs m = some test)
    (go : test = true → tf.fn_code = pre ++ ac ∧ label_pos lbl 0 tf.fn_code = some (list_length_z pre)) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧
      At abi ge tf b t (if test then ac else k) ∧ ∀ r, r ≠ .PC → t r = rs r := by
  have loc' := loc
  obtain ⟨xf, gp, mid, suf, fn, gr, code, _, hm, hs, pc, here, next⟩ := At.expose (p := [i]) loc
  have shapes := (groups_shape gr).1.split
  have shape := shapes.2
  obtain ⟨⟨j, c⟩, rfl⟩ : ∃ g, mid = [g] := by
    cases mid with
    | nil => cases hm
    | cons g mid =>
      cases mid with
      | nil => exact ⟨g, rfl⟩
      | cons => simp at hm
  obtain rfl : j = i := by simpa using hm
  have flat : flatten [(j, c)] = c := by simp [flatten]
  rw [flat] at here code next
  cases shape with
  | cons ex _ =>
  rcases ex.branch d with rfl | ⟨i', rfl, d', t'⟩
  · cases test with
    | false =>
      refine ⟨nextinstr rs, plus_one _ (step_at abi here (by simp [not_sp d])
        (fun f => by rw [exec_taken d ev]; rfl)), next _ ?_, fun r hr => next_other hr⟩
      change Val.offset_ptr (rs .PC) POfs.one = _
      rw [pc]
      exact congrArg _ (position_next _ _)
    | true =>
      obtain ⟨hc, hl⟩ := go rfl
      obtain ⟨xf', ofs, fn', jump, after⟩ := loc'.goto hc hl
      cases fn.symm.trans fn'
      obtain ⟨b', ofs', f, pc', fn'', find⟩ := here.fetch
      cases (Val.Vptr.inj (pc.symm.trans pc')).1
      cases fn.symm.trans fn''
      refine ⟨Asm.set rs .PC (.Vptr b ofs), plus_one _ ?_, after _ rfl, fun r hr => if_neg hr⟩
      refine .internal b ofs' xf j rs m _ m pc' fn find (by simp [not_sp d]) ?_
      rw [exec_taken d ev]
      exact jump rs m ⟨_, pc⟩
  · have ev' : taken i' rs m = some (!test) := by rw [t' rs m fl, ev]; rfl
    have reserved : ∀ x ∈ flatten gp ++ [i', .Pb lbl], x ≠ .Plabel (later (fresh tf.fn_code) gp.length) := by
      rintro x hx rfl
      rcases List.mem_append.mp hx with hx | hx
      · rcases shapes.1.labels hx with h | ⟨n, hn, h⟩
        · have inside : Instruction.Plabel (later (fresh tf.fn_code) gp.length) ∈ tf.fn_code := by
            have map := (groups_shape gr).2
            rw [List.map_append, List.singleton_append] at map
            exact mem_left h map
          have below := fresh_above _ inside
          rw [later_toNat] at below
          omega
        · have e := congrArg Pos.toNat h
          rw [later_toNat, later_toNat] at e
          omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx
        · cases d'
        · cases hx
    obtain ⟨b', ofs', f, pc', fn'', find⟩ := here.fetch
    cases (Val.Vptr.inj (pc.symm.trans pc')).1
    cases fn.symm.trans fn''
    cases test with
    | false =>
      refine ⟨_, plus_one _ (.internal b ofs' xf i' rs m _ m pc' fn find (by simp [not_sp d'])
        ((exec_taken d' ev' rel ge xf).trans (goto_position (c := flatten suf) ?_ reserved pc m))),
        next _ ?_, fun r hr => if_neg hr⟩
      · rw [code]; simp
      · show Val.Vptr b _ = _
        simp
    | true =>
      obtain ⟨hc, hl⟩ := go rfl
      obtain ⟨xf', ofs, fn', jump, after⟩ := loc'.goto hc hl
      cases fn.symm.trans fn'
      have first : Expanded.Step abi rel ge (.State rs m) E0 (.State (nextinstr rs) m) :=
        .internal b ofs' xf i' rs m _ m pc' fn find (by simp [not_sp d'])
          ((exec_taken d' ev' rel ge xf).trans rfl)
      have here' := here.next (rs' := nextinstr rs) rfl
      obtain ⟨b₂, ofs₂, f₂, pc₂, fn₂, find₂⟩ := here'.fetch
      have eq : b = b₂ := by
        have h : nextinstr rs .PC = Val.offset_ptr (rs .PC) POfs.one := rfl
        rw [pc] at h
        exact (Val.Vptr.inj (h.symm.trans pc₂)).1
      subst eq
      cases fn.symm.trans fn₂
      refine ⟨Asm.set (nextinstr rs) .PC (.Vptr b ofs), plus_two _ first (.internal b ofs₂ xf (.Pb lbl)
        (nextinstr rs) m _ m pc₂ fn find₂ (by simp [Expanded.usesSP, Expanded.accessOf])
        (jump (nextinstr rs) m ⟨_, pc₂⟩)) rfl, after _ rfl, ?_⟩
      intro r hr
      rw [Asm.set, if_neg hr, next_other hr]

end LCC.AArch64.Expand
