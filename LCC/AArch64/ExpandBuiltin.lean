/-
  Builtins in expanded assembly: annotations, debug marks and inline
  assembly, which stay, and the known builtins that turn into instructions.
  Block copies, volatile accesses and builtins to which CompCert gives no
  meaning stay as a mark in front of their code.
  `covered` lists what the proof handles: everything except `va_start`.
-/
import LCC.AArch64.ExpandEntry
import LCC.AArch64.AsmBuiltin

namespace LCC.AArch64.Expand
open Asm Asmgen Smallstep

def knownBuiltin (name : String) (sg : Signature) : Option standard_builtin :=
  lookup_builtin standard_builtin_sig name sg standard_builtin_table

def coveredExternal : ExternalFunction → Bool
  | .EF_annot .. | .EF_debug .. | .EF_inline_asm .. | .EF_annot_val .. => true
  | .EF_builtin name sg => match knownBuiltin name sg with
    | some .BI_fsqrt | some .BI_i16_bswap | some .BI_i32_bswap | some .BI_i64_bswap
    | some .BI_unreachable => true
    | _ => specified (.EF_builtin name sg)
  | ef => specified ef

def covered : Instruction → Bool
  | .Pbuiltin ef _ _ => coveredExternal ef
  | _ => true

/-! ## Values -/

private theorem testBit_pair (a b i : Nat) (hb : b < 256) :
    (256 * a + b).testBit i = if i < 8 then b.testBit i else a.testBit (i - 8) :=
  Nat.testBit_two_pow_mul_add a (i := 8) hb i

theorem bswap16_value (n : Int32) :
    I32.repr (decode_int (encode_int 2 (I32.unsigned n)).reverse) =
      I32.and (Expanded.halfswap n 0x00ff00ff#32) (I32.repr 0xffff) := by
  have e : decode_int (encode_int 2 (I32.unsigned n)).reverse =
      ((256 * (n.toNat % 256) + n.toNat / 256 % 256 : Nat) : Int) := by
    have u : I32.unsigned n = (n.toNat : Int) := rfl
    have b : ∀ x : Nat, (BitVec.ofInt 8 (x : Int)).toNat = x % 256 := by
      intro x
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    have d : (n.toNat : Int) / 256 = ((n.toNat / 256 : Nat) : Int) := by omega
    simp only [encode_int, bytes_of_int, rev_if_be, LCC.Archi.big_endian, if_false, Bool.false_eq_true,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, decode_int,
      int_of_bytes, u, b, d]
    omega
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.ofInt 32 _).getLsbD i = ((Expanded.halfswap n 0x00ff00ff#32) &&& BitVec.ofInt 32 0xffff).getLsbD i
  rw [show BitVec.ofInt 32 ((256 * (n.toNat % 256) + n.toNat / 256 % 256 : Nat) : Int) =
    BitVec.ofNat 32 (256 * (n.toNat % 256) + n.toNat / 256 % 256) from BitVec.ofInt_natCast _ _]
  rw [BitVec.getLsbD_ofNat, testBit_pair _ _ _ (Nat.mod_lt _ (by decide))]
  have low : ∀ x k : Nat, (x % 256).testBit k = (decide (k < 8) && x.testBit k) :=
    fun x k => Nat.testBit_mod_two_pow x 8 k
  have high : ∀ x k : Nat, (x / 256).testBit k = x.testBit (k + 8) := fun x k => by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow]
  simp only [low, high, Expanded.halfswap, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  have mask : ∀ k, k < 32 → (0x00ff00ff#32).getLsbD k =
      (decide (k < 8) || (decide (16 ≤ k) && decide (k < 24))) := by decide
  have mask' : ∀ k, k < 32 → (BitVec.ofInt 32 0xffff).getLsbD k = decide (k < 16) := by decide
  rw [mask i hi, mask' i hi]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, hi, Nat.add_comm 8 i, ← BitVec.testBit_toNat]
  · rw [mask (i - 8) (by omega)]
    by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, hi, show ¬ 16 ≤ i by omega, ← BitVec.testBit_toNat]
    · simp [h8, h16, show ¬ i - 8 < 8 by omega]

/-! ## Builtins that stay -/

variable [ExternalCalls] {abi : Archi.AbiKind} {rel : Relocation} {ge : Genv} {tf : Asm.Function}
    {fb : Block} {rs : Regset} {k : Code}

/-- Registers after the call of a builtin that stays in the code, in front of
    `n` instructions. -/
def marked (n : Nat) (ef : ExternalFunction) (res : BuiltinRes Preg) (v : Val) (rs : Regset) : Regset :=
  Expanded.pass n (set_res res v
    (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs))

omit [ExternalCalls] in
/-- The code after an instruction, and a jump over a part of it. -/
theorem located_pass {i : Instruction} {body c : Code} (loc : Located ge rs (i :: (body ++ c))) :
    ∃ b ofs f, rs .PC = .Vptr b ofs ∧ LCC.Genv.find_funct_ptr ge b = some (.Internal f) ∧
      find_instr (POfs.unsigned ofs) f.fn_code = some i ∧
      body <+: f.fn_code.drop ((POfs.unsigned ofs).toNat + 1) ∧
      ∀ t, t .PC = Val.offset_ptr (rs .PC) (POfs.repr (body.length + 1)) → Located ge t c := by
  obtain ⟨b, f, pre, fn, bound, code, pc⟩ := loc
  have low : list_length_z pre ≤ POfs.max_unsigned := by
    rw [code] at bound
    simp only [list_length_z, List.length_append, List.length_cons] at bound ⊢
    omega
  refine ⟨b, _, f, pc, fn, ?_, ?_, fun t ht => ⟨b, f, pre ++ i :: body, fn, bound, by simp [code], ?_⟩⟩
  · rw [position_unsigned low, code, find_instr_append]
  · rw [position_unsigned low, code, show (list_length_z pre).toNat + 1 = pre.length + 1 from by simp [list_length_z],
      ← List.drop_drop, List.drop_left]
    exact List.prefix_append _ _
  · rw [ht, pc]
    simp only [Val.offset_ptr, list_length_z, List.length_append, List.length_cons, Int.natCast_add,
      Int.natCast_one, POfs.add, POfs.repr, I64.add, I64.repr, ← BitVec.ofInt_add]

/-- A replacement that starts with a builtin and its code, and continues with
    ordinary instructions. -/
theorem At.marked {i : Instruction} {ef : ExternalFunction} {args : List (BuiltinArg Preg)}
    {res : BuiltinRes Preg} {m m' : Mem} {vs : List Val} {tr : Trace} {v : Val} {Q : Regset → Prop}
    (loc : At abi ge tf fb rs (i :: k)) (keep : Expanded.kept ef = true)
    (arg : EvalBuiltinArgs (LCC.Genv.to_senv ge) rs (rs .SP) m args vs)
    (call : external_call ef (LCC.Genv.to_senv ge) vs m tr v m')
    (al : specified ef = true → Expanded.Aligned (rs .SP))
    (npc : ∀ n, Expand.marked n ef res v rs .PC = Val.offset_ptr (rs .PC) (POfs.repr (n + 1)))
    (x : ∀ l c, Expansion (envOf abi tf) l i c → ∃ lbl body c', builtinBody lbl ef args res = .ok body ∧
      c = .Pbuiltin ef args res :: (body ++ c') ∧
      ∃ t, Exec rel ge c' (Expand.marked body.length ef res v rs) m' t m' ∧ Q t) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) tr (.State t m') ∧
      At abi ge tf fb t k ∧ Q t := by
  obtain ⟨xf, gp, mid, suf, fn, gr, code, _, hm, hs, pc, here, next⟩ := At.expose (p := [i]) loc
  have shape := (groups_shape gr).1.split.2
  obtain ⟨⟨i', c⟩, rfl⟩ : ∃ g, mid = [g] := by
    cases mid with
    | nil => cases hm
    | cons g mid =>
      cases mid with
      | nil => exact ⟨g, rfl⟩
      | cons => simp at hm
  obtain rfl : i' = i := by simpa using hm
  rw [show flatten [(i', c)] = c by simp [flatten]] at here code next
  cases shape with
  | cons ex _ =>
    obtain ⟨lbl, body, c', hb, rfl, t, run, q⟩ := x _ _ ex
    rw [List.cons_append, List.append_assoc] at here
    obtain ⟨b, ofs, f, atPC, fn', find, inside, over⟩ := located_pass here
    have first : Expanded.Step abi rel ge (.State rs m) tr
        (.State (Expand.marked body.length ef res v rs) m') :=
      .builtin b ofs f ef args res rs m vs tr v _ m' lbl body atPC fn' find keep hb inside al arg call rfl
    obtain ⟨star, _, after, same⟩ := run.steps abi (over _ (npc _))
    refine ⟨t, .left first star (E0_right _).symm, next t ?_, q⟩
    exact located_after fn (by rw [code, List.append_assoc]) after
      (same fb ⟨_, by rw [npc, pc]; rfl⟩)

omit [ExternalCalls]

/-- The effect of a builtin on the machine, compared with Mach. -/
structure Effects (ef : ExternalFunction) (res : BuiltinRes Mreg) (v : Val) (rs t : Regset) : Prop where
  sp : t .SP = rs .SP
  flags : Flags rs → Flags t
  agree : Agree (Mach.set_res res v (Mach.undef_regs (destroyed_by_builtin ef) (rs ∘ preg_of))) t

theorem undef_crbits (l : List Preg) (hl : ∀ c, .CR c ∉ l) (rs : Regset) (c : Crbit) :
    undef_regs l rs (.CR c) = rs (.CR c) := by
  induction l generalizing rs with
  | nil => rfl
  | cons a l ih =>
    have h : ∀ c, Preg.CR c ≠ a ∧ Preg.CR c ∉ l := fun c => by simpa using hl c
    change undef_regs l (Asm.set rs a .Vundef) _ = _
    rw [ih (fun c => (h c).2), Asm.set, if_neg (h c).1]

theorem set_res_crbits (res : BuiltinRes Mreg) (v : Val) (rs : Regset) (c : Crbit) :
    set_res (map_builtin_res preg_of res) v rs (.CR c) = rs (.CR c) := by
  induction res generalizing v rs with
  | BR_none => rfl
  | BR dst => exact if_neg (by cases dst <;> simp [preg_of])
  | BR_splitlong _ _ hi lo =>
    simp only [map_builtin_res, set_res]
    rw [lo, hi]

theorem marked_effects (n : Nat) (ef : ExternalFunction) (res : BuiltinRes Mreg) (v : Val) (rs : Regset) :
    Effects ef res v rs (marked n ef (map_builtin_res preg_of res) v rs) ∧
      marked n ef (map_builtin_res preg_of res) v rs .PC =
        Val.offset_ptr (rs .PC) (POfs.repr (n + 1)) := by
  have agree : Agree (rs ∘ preg_of) rs := fun _ => .lessdef_refl _
  obtain ⟨pc, sp, agree'⟩ := builtin_clobbers agree (destroyed_by_builtin ef)
  obtain ⟨pc', sp', agree''⟩ := builtin_result res agree' (.lessdef_refl v)
  refine ⟨⟨sp'.trans sp, fun fl => fl.keep fun c => ?_, ?_⟩, ?_⟩
  rotate_left
  · intro r
    have e : marked n ef (map_builtin_res preg_of res) v rs (preg_of r) = set_res (map_builtin_res preg_of res) v
        (undef_regs (.IR .X16 :: .IR .X30 :: (destroyed_by_builtin ef).map preg_of) rs) (preg_of r) :=
      if_neg (preg_not_reserved r).2.2.2.2
    rw [e]
    exact agree'' r
  rotate_right
  · change set_res (map_builtin_res preg_of res) v _ (.CR c) = _
    rw [set_res_crbits, undef_crbits]
    intro c h
    simp only [List.mem_cons, List.mem_map, reduceCtorEq, false_or] at h
    obtain ⟨r, _, h⟩ := h
    cases r <;> cases h
  · change Val.offset_ptr (set_res (map_builtin_res preg_of res) v _ .PC) (POfs.repr (n + 1)) = _
    rw [pc', pc]

/-! ## Known builtins -/

theorem lookup_builtin_mem {A : Type} {sig_of : A → Signature} {name : String} {sg : Signature} {b : A}
    {l : List (String × A)} (h : lookup_builtin sig_of name sg l = some b) : (name, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨n, c⟩ := x
    simp only [lookup_builtin] at h
    split at h
    · rename_i e
      cases h
      rw [e.1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem expand_int {e : Env} {name : String} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg}
    {c : Code} {g : Ireg → Ireg → Code} (va : name ≠ "__builtin_va_start")
    (look : ∀ r a, (inlineInt r a).lookup name = some (g r a)) (none : inlineNone.lookup name = none)
    (float : ∀ r a, (inlineFloat r a).lookup name = Option.none)
    (h : expandInline e name args res = .ok c) :
    ∃ r a, args = [.BA (.IR a)] ∧ res = .BR (.IR r) ∧ c = g r a := by
  unfold expandInline at h
  dsimp only at h
  split at h
  · rw [none] at h; cases h
  · rw [if_neg va] at h
    split at h
    · rw [look] at h
      cases h
      exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · rw [float] at h; cases h
    · cases h
  · cases h

theorem expand_sqrt {e : Env} {name : String} {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg}
    {c : Code} (hn : name = "__builtin_fsqrt" ∨ name = "__builtin_sqrt")
    (h : expandInline e name args res = .ok c) :
    ∃ r a, args = [.BA (.FR a)] ∧ res = .BR (.FR r) ∧ c = [.Pfsqrt .D r a] := by
  unfold expandInline at h
  dsimp only at h
  split at h
  · rcases hn with rfl | rfl <;> cases h
  · rw [if_neg (by rcases hn with rfl | rfl <;> decide)] at h
    split at h
    · rcases hn with rfl | rfl <;> cases h
    · cases h
  · split at h
    · rcases hn with rfl | rfl <;> cases h <;> exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  · cases h

private theorem crbit_not_preg (d : Mreg) (c : Crbit) : Preg.CR c ≠ preg_of d := by
  cases d <;> simp [preg_of]

/-- A builtin that leaves its value in one register. -/
theorem result_effects {ef : ExternalFunction} {d : Mreg} {v : Val} {rs t : Regset}
    (h : Keeps [.IR .X16, .IR .X30, preg_of d] rs t) (val : t (preg_of d) = v)
    (hd : destroyed_by_builtin ef = []) : Effects ef (.BR d) v rs t := by
  refine ⟨h _ (by simp) ?_, fun fl => h.flags fl fun c => ?_, fun r => ?_⟩
  · simp [Ne.symm (preg_not_reserved d).2.2.2.1]
  · simp [crbit_not_preg d c]
  · rw [hd]
    by_cases e : r = d
    · subst e
      simp only [Mach.set_res, Mach.Regmap.set, if_true, val]
      exact .lessdef_refl _
    · have res := preg_not_reserved r
      have ne : preg_of r ≠ preg_of d := fun x => e (preg_of_injective x)
      rw [h _ res.2.2.2.2 (by simp [res.1, res.2.2.1, ne])]
      simp only [Mach.set_res, Mach.Regmap.set, if_neg e]
      exact .lessdef_refl _

private theorem map_one_arg {args : List (BuiltinArg Mreg)} {r : Preg}
    (h : args.map (map_builtin_arg preg_of) = [.BA r]) : ∃ a, args = [.BA a] ∧ preg_of a = r := by
  match args, h with
  | [.BA a], h => exact ⟨a, rfl, by simpa [map_builtin_arg] using h⟩

private theorem map_one_res {res : BuiltinRes Mreg} {r : Preg}
    (h : map_builtin_res preg_of res = .BR r) : ∃ d, res = .BR d ∧ preg_of d = r := by
  cases res <;> cases h
  exact ⟨_, rfl, rfl⟩

theorem one_arg {ge : Senv.T} {rs : Regset} {sp : Val} {m : Mem} {r : Preg} {vs : List Val}
    (h : EvalBuiltinArgs ge rs sp m [.BA r] vs) : vs = [rs r] := by
  cases h with
  | cons h t =>
    cases h
    cases t
    rfl

/-- Values of the known integer builtins and the square root. -/
private theorem known_call [ExternalCalls] {name : String} {sg : Signature} {bf : standard_builtin}
    {sge : Senv.T} {vs : List Val} {m m' : Mem} {tr : Trace} {v : Val}
    (known : knownBuiltin name sg = some bf)
    (call : external_call (.EF_builtin name sg) sge vs m tr v m') :
    tr = E0 ∧ m' = m ∧ builtin_function_sem bf vs = some v := by
  change builtin_or_external_sem name sg sge vs m tr v m' at call
  unfold builtin_or_external_sem at call
  rw [show lookup_builtin standard_builtin_sig name sg standard_builtin_table = some bf from known] at call
  cases call with
  | intro _ _ h => exact ⟨rfl, rfl, h⟩

/-- CompCert has no meaning for the names in `extraBuiltins`. -/
theorem known_ordinary {name : String} {sg : Signature} {bf : standard_builtin} (h : knownBuiltin name sg = some bf) :
    ExtraBuiltin.lookup name sg = none := by
  have disjoint : ∀ x ∈ extraBuiltins, x.1 ∉ standard_builtin_table.map Prod.fst := by decide
  cases h' : ExtraBuiltin.lookup name sg with
  | none => rfl
  | some b =>
    exact absurd (List.mem_map.mpr ⟨_, lookup_builtin_mem h, rfl⟩) (disjoint _ (lookup_builtin_mem h'))

theorem extra_unknown {name : String} {sg : Signature} {b : ExtraBuiltin} (h : ExtraBuiltin.lookup name sg = some b) :
    lookup_builtin standard_builtin_sig name sg standard_builtin_table = none := by
  cases h' : knownBuiltin name sg with
  | none => exact h'
  | some bf => rw [known_ordinary h'] at h; cases h

private theorem builtin_expansion {e : Env} {l : Label} {name : String} {sg : Signature}
    {args : List (BuiltinArg Preg)} {res : BuiltinRes Preg} {c : Code} (plain : ExtraBuiltin.lookup name sg = none)
    (h : Expansion e l (.Pbuiltin (.EF_builtin name sg) args res) c) :
    expandInline e name args res = .ok c := by
  cases h with
  | long h => cases h
  | direct h =>
    change expandBuiltin e l (.EF_builtin name sg) args res = .ok c at h
    simpa only [expandBuiltin, specified, plain, Option.isSome_none, Bool.false_eq_true, if_false] using h

section
variable [ExternalCalls]

/-- One instruction from one register to another. -/
private theorem unary_step {name : String} {sg : Signature} (plain : ExtraBuiltin.lookup name sg = none) {args : List (BuiltinArg Mreg)}
    {res : BuiltinRes Mreg} {m : Mem} {vs : List Val} {v : Val}
    {reg : Type} {inj : reg → Preg} {g : reg → reg → Code} {f : Val → Val}
    (loc : At abi ge tf fb rs (.Pbuiltin (.EF_builtin name sg) (args.map (map_builtin_arg preg_of))
      (map_builtin_res preg_of res) :: k))
    (arg : EvalBuiltinArgs (LCC.Genv.to_senv ge) rs (rs .SP) m (args.map (map_builtin_arg preg_of)) vs)
    (shape : ∀ {e a r c}, expandInline e name a r = .ok c →
      ∃ rd ra, a = [.BA (inj ra)] ∧ r = .BR (inj rd) ∧ c = g rd ra)
    (nonempty : ∀ rd ra, g rd ra ≠ [])
    (exec : ∀ rd ra, ∃ t, Exec rel ge (g rd ra) rs m t m ∧ t (inj rd) = f (rs (inj ra)) ∧
      Keeps [inj rd] rs t)
    (value : ∀ x, vs = [x] → f x = v) :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) E0 (.State t m) ∧ At abi ge tf fb t k ∧
      Effects (.EF_builtin name sg) res v rs t := by
  obtain ⟨t, m', _, plus, next, rfl, eff⟩ := loc.exec (rel := rel) (m := m)
    (Q := fun t m' => m = m' ∧ Effects (.EF_builtin name sg) res v rs t) (by
      intro l c hc
      obtain ⟨rd, ra, ha, hr, rfl⟩ := shape (builtin_expansion plain hc)
      obtain ⟨d, rfl, hd⟩ := map_one_res hr
      rw [ha] at arg
      have hv := value _ (one_arg arg)
      obtain ⟨t, run, val, keep⟩ := exec rd ra
      refine ⟨t, m, run, rfl, result_effects (keep.wider (by simp [hd])) (by rw [hd, val, hv]) rfl⟩)
  refine ⟨t, plus fun l c hc => ?_, next, eff⟩
  obtain ⟨rd, ra, _, _, rfl⟩ := shape (builtin_expansion plain hc)
  exact nonempty rd ra

omit [ExternalCalls] in
theorem exec_write {i : Instruction} {r : Preg} {v : Val} {m : Mem} (hr : r ≠ .PC)
    (h : ∀ f, Expanded.exec rel ge f i rs m = .Next (write rs r v) m)
    (al : Expanded.usesSP i = false) :
    ∃ t, Exec rel ge [i] rs m t m ∧ t r = v ∧ Keeps [r] rs t := by
  refine ⟨_, .one h (by simp [al]) ?_, ?_, Keeps.write rs r v⟩
  · simp [write, nextinstr, Asm.set, Ne.symm hr]
  · simp [write, nextinstr, Asm.set, hr]

/-- The builtins of `coveredExternal`, wherever expansion accepts them. -/
theorem At.builtin {ef : ExternalFunction} {args : List (BuiltinArg Mreg)}
    {res : BuiltinRes Mreg} {m m' : Mem} {vs : List Val} {tr : Trace} {v : Val}
    (loc : At abi ge tf fb rs (.Pbuiltin ef (args.map (map_builtin_arg preg_of))
      (map_builtin_res preg_of res) :: k))
    (cov : coveredExternal ef = true) (al : Expanded.Aligned (rs .SP))
    (arg : EvalBuiltinArgs (LCC.Genv.to_senv ge) rs (rs .SP) m (args.map (map_builtin_arg preg_of)) vs)
    (call : external_call ef (LCC.Genv.to_senv ge) vs m tr v m') :
    ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) tr (.State t m') ∧ At abi ge tf fb t k ∧
      Effects ef res v rs t := by
  have stays : Expanded.kept ef = true → (∀ l c, Expansion (envOf abi tf) l
      (.Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res)) c →
      ∃ lbl body c', builtinBody lbl ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) =
          .ok body ∧
        c = .Pbuiltin ef (args.map (map_builtin_arg preg_of)) (map_builtin_res preg_of res) :: (body ++ c') ∧
        (c' = [] ∨ c' = [.Pnop])) →
      ∃ t, Plus (Expanded.Step abi rel) ge (.State rs m) tr (.State t m') ∧ At abi ge tf fb t k ∧
        Effects ef res v rs t := by
    intro keep shape
    refine loc.marked keep arg call (fun _ => al) (fun n => (marked_effects n ef res v rs).2) fun l c hc => ?_
    obtain ⟨lbl, body, c', hb, e, h⟩ := shape l c hc
    have eff := (marked_effects body.length ef res v rs).1
    refine ⟨lbl, body, c', hb, e, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨_, .nil, eff⟩
    · exact ⟨_, .one (fun _ => rfl) (fun h => by cases h) rfl, eff.sp, fun fl => (eff.flags fl).next,
        eff.agree.next⟩
  cases ef with
  | EF_annot kind text targs =>
    refine stays rfl fun l c hc => ?_
    cases hc with
    | long h => cases h
    | direct h =>
      cases h
      refine ⟨l, [], _, rfl, congrArg (_ :: ·) (List.nil_append _).symm, ?_⟩
      split
      · exact .inr rfl
      · exact .inl rfl
  | EF_debug _ _ _ | EF_inline_asm _ _ _ =>
    refine stays rfl fun l c hc => ?_
    cases hc with
    | long h => cases h
    | direct h =>
      cases h
      exact ⟨l, [], [], rfl, rfl, .inl rfl⟩
  | EF_vload _ | EF_vstore _ | EF_memcpy _ _ =>
    refine stays rfl fun l c hc => ?_
    cases hc with
    | long h => cases h
    | direct h =>
      obtain ⟨body, hb, rfl⟩ := expandBuiltin_kept h
      exact ⟨l, body, [], hb, by rw [List.append_nil], .inl rfl⟩
  | EF_annot_val kind text targ =>
    change ExtcallAnnotValSem text targ (LCC.Genv.to_senv ge) vs m tr v m' at call
    cases call with
    | intro _ _ ev match_ev =>
    refine loc.marked (ef := .EF_annot kind text [targ]) (res := .BR_none) (v := .Vundef)
      (rel := rel) rfl arg (.intro _ _ _ (.evl_match_cons match_ev .evl_match_nil)) (fun h => by cases h)
      (fun _ => rfl) fun l c hc => ?_
    have h : annotVal kind text targ (args.map (map_builtin_arg preg_of))
        (map_builtin_res preg_of res) = .ok c := by
      cases hc with
      | long h => cases h
      | direct h => exact h
    have keep : Keeps [.IR .X16, .IR .X30] rs (Expand.marked 0 (.EF_annot kind text [targ]) .BR_none .Vundef rs) := by
      intro r hr hl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
      simp [Expand.marked, Expanded.pass, Asm.set, hr, set_res, destroyed_by_builtin, undef_regs, hl.1, hl.2]
    have finish : ∀ {src dst : Preg} {mov : Instruction},
        args.map (map_builtin_arg preg_of) = [.BA src] → map_builtin_res preg_of res = .BR dst →
        (∀ (u : Regset) f, Expanded.exec rel ge f mov u m = .Next (write u dst (u src)) m) →
        Expanded.usesSP mov = false → ∀ [Decidable (dst = src)],
        ∃ t, Exec rel ge (if dst = src then [] else [mov])
          (Expand.marked 0 (.EF_annot kind text [targ]) .BR_none .Vundef rs) m t m ∧
          Effects (.EF_annot_val kind text targ) res v rs t := by
      intro src dst mov ha hr move al _
      obtain ⟨a, rfl, hsrc⟩ := map_one_arg ha
      obtain ⟨d, rfl, hdst⟩ := map_one_res hr
      rw [ha] at arg
      have hv : v = rs src := (List.cons.inj (one_arg arg)).1
      have res₁ := preg_not_reserved a
      have at_src := keep src (hsrc ▸ res₁.2.2.2.2) (by rw [← hsrc]; simp [res₁.1, res₁.2.2.1])
      split
      · rename_i e
        exact ⟨_, .nil, result_effects (keep.wider (by simp)) (by rw [hdst, e, at_src, hv]) rfl⟩
      · have npc : dst ≠ .PC := hdst ▸ (preg_not_reserved d).2.2.2.2
        obtain ⟨t, run, val, keep'⟩ := exec_write (rel := rel) (ge := ge) (m := m) npc (move _) al
        exact ⟨t, run, result_effects ((keep.wider (by simp)).trans (keep'.wider (by simp [hdst])))
          (by rw [hdst, val, at_src, hv]) rfl⟩
    unfold annotVal at h
    dsimp only at h
    split at h
    · rename_i src dst ha hr
      cases h
      refine ⟨l, [], _, rfl, congrArg (_ :: ·) (List.nil_append _).symm, ?_⟩
      have := finish (mov := .Pmov (.RR1 dst) (.RR1 src)) ha hr (fun _ _ => rfl) rfl
      simpa only [Preg.IR.injEq, List.length_nil] using this
    · rename_i src dst ha hr
      cases h
      refine ⟨l, [], _, rfl, congrArg (_ :: ·) (List.nil_append _).symm, ?_⟩
      have := finish (mov := .Pfmov dst src) ha hr (fun _ _ => rfl) rfl
      simpa only [Preg.FR.injEq, List.length_nil] using this
    · cases h
  | EF_builtin name sg =>
    cases known : knownBuiltin name sg with
    | none =>
      simp only [coveredExternal, known] at cov
      refine stays cov fun l c hc => ?_
      cases hc with
      | long h => cases h
      | direct h =>
        change expandBuiltin _ l (.EF_builtin name sg) _ _ = .ok c at h
        simp only [expandBuiltin, cov, if_true] at h
        obtain ⟨body, hb, rfl⟩ := expandBuiltin_kept h
        exact ⟨l, body, [], hb, by rw [List.append_nil], .inl rfl⟩
    | some bf =>
      obtain ⟨rfl, rfl, sem⟩ := known_call known call
      have mem := lookup_builtin_mem known
      have plain := known_ordinary known
      cases bf <;> simp only [coveredExternal, known, specified, plain, Option.isSome_none, Bool.false_eq_true] at cov
      case BI_fsqrt =>
        refine unary_step plain (inj := Preg.FR) (g := fun r a => [.Pfsqrt .D r a]) (f := Expanded.fsqrt .D)
          loc arg (expand_sqrt ?_) (by simp)
          (fun rd ra => exec_write (by simp) (fun _ => rfl) rfl) ?_
        · simpa [standard_builtin_table] using mem
        · rintro x rfl
          cases x <;> cases sem <;> rfl
      case BI_i32_bswap =>
        have hn : name = "__builtin_bswap" ∨ name = "__builtin_bswap32" := by
          simpa [standard_builtin_table] using mem
        refine unary_step plain (inj := Preg.IR) (g := fun r a => [.Prev .W r a])
          (f := Expanded.onInt Expanded.byteswap32) loc arg
          (expand_int (by rcases hn with rfl | rfl <;> decide) ?_ ?_ ?_) (by simp)
          (fun rd ra => exec_write (by simp) (fun _ => rfl) rfl) ?_
        · intro r a; rcases hn with rfl | rfl <;> rfl
        · rcases hn with rfl | rfl <;> rfl
        · intro r a; rcases hn with rfl | rfl <;> rfl
        · rintro x rfl
          cases x <;> cases sem <;> rfl
      case BI_i64_bswap =>
        have hn : name = "__builtin_bswap64" := by simpa [standard_builtin_table] using mem
        subst hn
        refine unary_step plain (inj := Preg.IR) (g := fun r a => [.Prev .X r a])
          (f := Expanded.onLong Expanded.byteswap64) loc arg
          (expand_int (by decide) (fun _ _ => rfl) rfl fun _ _ => rfl) (by simp)
          (fun rd ra => exec_write (by simp) (fun _ => rfl) rfl) ?_
        · rintro x rfl
          cases x <;> cases sem <;> rfl
      case BI_i16_bswap =>
        have hn : name = "__builtin_bswap16" := by simpa [standard_builtin_table] using mem
        subst hn
        refine unary_step plain (inj := Preg.IR) (g := fun r a => [.Prev16 .W r a, .Pandimm .W r (.RR0 r) 0xffff])
          (f := fun x => Val.and (Expanded.onInt (Expanded.halfswap · 0x00ff00ff#32) x)
            (.Vint (I32.repr 0xffff))) loc arg
          (expand_int (by decide) (fun _ _ => rfl) rfl fun _ _ => rfl) (by simp) (fun rd ra => ?_) ?_
        · obtain ⟨t, run, val, keep⟩ := exec_write (rel := rel) (ge := ge) (m := m') (rs := rs)
            (i := .Prev16 .W rd ra) (r := .IR rd) (by simp) (fun _ => rfl) rfl
          obtain ⟨u, run', val', keep'⟩ := exec_write (rel := rel) (ge := ge) (m := m') (rs := t)
            (i := .Pandimm .W rd (.RR0 rd) 0xffff) (r := .IR rd) (by simp) (fun _ => rfl) rfl
          refine ⟨u, run.append run', ?_, keep.trans keep'⟩
          rw [val']
          change Val.and (t (.IR rd)) _ = _
          rw [val]
          rfl
        · rintro x rfl
          cases x <;> cases sem <;> try rfl
          rename_i n
          change Val.Vint (I32.and _ _) = .Vint _
          rw [← bswap16_value]
      case BI_unreachable => cases sem
  | _ => cases cov

end

end LCC.AArch64.Expand
